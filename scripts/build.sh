#!/usr/bin/env bash
# build.sh —— MarkovUniqueness Lean 4 工程:同步源码 + 增量构建 / 冒烟 / 公理检查 / 单文件检查
#
# 用法(在任意目录执行均可):
#   scripts/build.sh                  同步 lean/ → 构建目录,然后 `lake build`(只编本项目默认目标)
#   scripts/build.sh module <目标>...  同步后只构建指定目标(例如 `module ClusterAlgebras MarkovUnicity`);
#                                      多代理并行时用这个,免得别人尚未写完的模块拖垮整体构建
#   scripts/build.sh smoke            同步后单独构建冒烟模块 MarkovUniqueness.Smoke
#   scripts/build.sh axioms           构建 MarkovUniqueness + ClusterAlgebras + MarkovUnicity + TauCeti + PaperLib,
#                                     对根定理跑 `#print axioms`,写 evidence/axioms-<date>.txt
#   scripts/build.sh check <file.lean> 对仓库内单个文件跑 `lake env lean <文件>`(不同步、不构建)
#   scripts/build.sh -h | --help      显示本说明
#
# 退出码:
#   0 成功
#   1 构建 / 检查失败(含 Mathlib 预检失败)
#   2 用法或环境错误(含工具链 / mathlib commit 与预编译缓存不一致)
#   3 公理检查不合格(出现非标准公理,或根定理没有出现在输出里)
#   4 源码扫描发现禁止记号(sorry / admit / axiom / native_decide)
#
# 约定:
#   * 仓库 lean/ 是唯一源码;构建目录 /mnt/mldata/math/markov-lean 是同步副本
#     (那里只应出现 .lake/ 与 README-DO-NOT-EDIT.txt)。
#   * 绝不执行 `lake build Mathlib`、`lake update`、`lake exe cache get`:
#     Mathlib 的 olean 是从 /home/mjif/goldbach-work/lean 真拷贝来的预编译产物,重编会毁掉增量构建。
#   * 失败时:完整日志写到 /tmp/markov-lean-env/last-build.log,stdout 打印尾部 40 行。
#   * 每次运行都在 /tmp/markov-lean-env/build-history.log 追加一行(时间、模式、退出码)。

set -uo pipefail

REPO="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
SRC="$REPO/lean"
BUILD="${MARKOV_LEAN_BUILD_DIR:-/mnt/mldata/math/markov-lean}"
TMP="${MARKOV_LEAN_TMP:-/tmp/markov-lean-env}"
EVIDENCE="$REPO/evidence"
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"

# 预编译 Mathlib 的工具链与 commit。改动其中任何一个都会让缓存失效、需要重编 Mathlib,
# 所以在构建前核对;真要换版本,连同这里和 lean/ 下的 lean-toolchain / lakefile / manifest 一起改。
EXPECTED_TOOLCHAIN="leanprover/lean4:v4.36.0"
EXPECTED_MATHLIB_REV="fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

# 根定理:`axioms` 模式的检查对象。真正的证明落地后,把根定理名加到这里。
# (MarkovUniqueness:陈述对齐引理、排序形式与无序形式的等价、对已废止字面版本的反驳;
#  ClusterAlgebras:上游 Vieta/下降/Markov 定理与 ℕ³ 桥接;
#  MarkovUnicity:上游互素/mod-32/特征根/酉分解/素数幂唯一与陈述等价桥接。)
#  TauCeti:上游 Markov 图连通与是树;PaperLib:上游猜想陈述与本仓库规范陈述的等价。
#  注意:名字里带撇号(如 isCharRoot')的条目必须用双引号包起来,否则 bash 会把它当成引号起点。
ROOT_THEOREMS=(
  MarkovUniqueness.markov_uniqueness_iff
  MarkovUniqueness.markov_uniqueness_of_conjecture
  MarkovUniqueness.markov_uniqueness_unordered_iff
  MarkovUniqueness.not_literal_ordered_statement
  MarkovUniqueness.descent
  MarkovUniqueness.descent_eq_iff
  MarkovUniqueness.middle_le_half_max
  MarkovUniqueness.collision_cross
  MarkovUniqueness.eq_of_dvd_cross
  MarkovUniqueness.pairwise_coprime
  MarkovUniqueness.odd_prime_dvd_mod_four
  MarkovUniqueness.pellSol_iff_markov
  MarkovUniqueness.pellStep_spec
  MarkovUniqueness.maxTriple_iff_small_pell
  MarkovUniqueness.collision_iff_two_small_pell
  MarkovUniqueness.isUniqueMarkov_iff_small_pell_unique
  MarkovUniqueness.pellSolSet_eq_elements
  MarkovUniqueness.markovUniquenessConjecture_iff_small_pell_unique
  MarkovUniqueness.gap_relation
  MarkovUniqueness.gap_gt
  MarkovUniqueness.small_window_int
  MarkovUniqueness.frobenius_identity
  MarkovUniqueness.no_mixed_sign
  MarkovUniqueness.sq_dvd_cross
  MarkovUniqueness.gap_core_identity
  MarkovUniqueness.gap_bound
  MarkovUniqueness.window_three
  MarkovUniqueness.gap_sq_bound
  MarkovUniqueness.gap_ge_two
  MarkovUniqueness.window_defect_bound
  "MarkovUniqueness.existsUnique_isCharRoot'"
  MarkovUniqueness.charRoot_left_child
  MarkovUniqueness.charRoot_right_child
  MarkovUniqueness.quadForm_child_reflected
  "MarkovUniqueness.isCharRoot'_lower_poly"
  "MarkovUniqueness.isCharRoot'_lower_rational"
  MarkovUniqueness.quadFormH_child_reflected
  "MarkovUniqueness.isCharRoot'_upper_poly"
  "MarkovUniqueness.isCharRoot'_upper_rational"
  MarkovUniqueness.charRootIntervalBound
  MarkovUniqueness.charRootRationalBound
  MarkovUniqueness.collision_R_lt
  MarkovUniqueness.collision_S_ge
  MarkovUniqueness.collision_minR_ge
  MarkovUniqueness.collision_z_ge_320
  ClusterAlgebras.IsMarkovTriple.markovMove
  ClusterAlgebras.isMarkovTriple_markovMoveSeq_one
  ClusterAlgebras.IsMarkovTriple.markovMove_apply_self_lt
  ClusterAlgebras.IsMarkovTriple.exists_markovMoveSeq_eq
  ClusterAlgebras.isMarkovTriple_fin_iff
  MarkovUnicity.markov_pairwise_coprime
  MarkovUnicity.markov_even_mod_32
  MarkovUnicity.markov_vieta_descend
  MarkovUnicity.markov_triple_unique_of_charRoot
  MarkovUnicity.markov_collision_unitary_split
  MarkovUnicity.markov_unique_prime_pow
  MarkovUnicity.markov_unique_two_mul_prime_pow
  MarkovUnicity.frobeniusMarkovUnicity_iff
  TauCeti.markoffGraph_connected
  TauCeti.markoffGraph_isTree
  Markoff.isMarkovUniqueAt_iff_ordered
  PaperLib.NumberTheory.Markoff.markovUniquenessConjecture_iff_markovUniqueness
)
ALLOWED_AXIOMS="propext Classical.choice Quot.sound"
FORBIDDEN_RE='\b(sorry|admit|axiom|native_decide)\b'

usage() { sed -n '2,/^$/p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; }
die() { printf 'build.sh: %s\n' "$*" >&2; printf 'EXIT=2\n'; exit 2; }
log() { printf '%s\n' "$*" >> "$LOG"; }

MODE="${1:-build}"
case "$MODE" in
  build|smoke|axioms) ;;
  module)
    [[ $# -ge 2 ]] || { usage >&2; die "module 需要至少一个目标:scripts/build.sh module <目标>..."; }
    ;;
  check)
    [[ $# -ge 2 && -n "${2:-}" ]] || { usage >&2; die "check 需要一个文件参数:scripts/build.sh check <file.lean>"; }
    ;;
  -h|--help|help) usage; exit 0 ;;
  *) usage >&2; die "未知参数:$MODE" ;;
esac

mkdir -p "$TMP" || die "无法创建 $TMP"
LOG="$TMP/run-$$.log"
: > "$LOG" || die "无法写入 $LOG"

[[ -d "$SRC" ]] || die "找不到源码目录 $SRC"
command -v lake >/dev/null 2>&1 || die "找不到 lake(应位于 \$HOME/.local/bin 或 \$HOME/.elan/bin)"
command -v rsync >/dev/null 2>&1 || die "找不到 rsync"
[[ -d "$BUILD/.lake/packages/mathlib" ]] || die "构建目录未就绪:$BUILD(.lake/packages/mathlib 不存在)"

# finish <rc>:统一收尾。成功打印完整日志,失败打印尾部 40 行并把完整日志存到 last-build.log。
finish() {
  local rc="$1"
  if [[ "$rc" -ne 0 ]]; then
    cp "$LOG" "$TMP/last-build.log" 2>/dev/null || true
    printf '==== 失败,退出码 %s;完整日志:%s ====\n' "$rc" "$TMP/last-build.log"
    tail -n 40 "$LOG"
  else
    cat "$LOG"
  fi
  printf '%s mode=%s rc=%s\n' "$(date -Is)" "$MODE" "$rc" >> "$TMP/build-history.log"
  printf 'EXIT=%s\n' "$rc"
  exit "$rc"
}

# 同步仓库源码到构建目录(排除 .lake 与 README-DO-NOT-EDIT.txt;--delete 清掉仓库已删的文件)。
sync_src() {
  local rc
  {
    printf '== %s rsync %s/ → %s/\n' "$(date -Is)" "$SRC" "$BUILD"
    rsync -a --delete --checksum --itemize-changes \
      --exclude '/.lake' --exclude '/README-DO-NOT-EDIT.txt' "$SRC/" "$BUILD/"
    rc=$?
    printf '== rsync 退出码 %s\n' "$rc"
  } >> "$LOG" 2>&1
  if [[ ! -f "$BUILD/README-DO-NOT-EDIT.txt" ]]; then
    cat > "$BUILD/README-DO-NOT-EDIT.txt" <<'EOF'
这里是同步副本,不要在此编辑!
源码在仓库 /mnt/f/AI-math/markov-uniqueness/lean/。
每次 scripts/build.sh 会用 rsync -a --delete 覆盖这里的源码(排除 .lake/ 与本文件)。
只应在这里出现:.lake/ 与本文件。
EOF
  fi
  return "$rc"
}

# 核对工具链与 mathlib commit 是否仍是预编译缓存对应的那一套。
check_pins() {
  local tc rev
  tc="$(tr -d '[:space:]' < "$BUILD/lean-toolchain" 2>/dev/null || true)"
  if [[ "$tc" != "$EXPECTED_TOOLCHAIN" ]]; then
    log "lean-toolchain 是 '$tc',预编译 Mathlib 需要 '$EXPECTED_TOOLCHAIN';拒绝构建(避免重编 Mathlib)。"
    return 2
  fi
  rev="$(git --no-optional-locks -C "$BUILD/.lake/packages/mathlib" rev-parse HEAD 2>/dev/null || true)"
  if [[ "$rev" != "$EXPECTED_MATHLIB_REV" ]]; then
    log "构建目录里 mathlib 的 HEAD 是 '$rev',预编译缓存对应 '$EXPECTED_MATHLIB_REV';拒绝构建。"
    return 2
  fi
  if ! grep -q "rev = \"$EXPECTED_MATHLIB_REV\"" "$BUILD/lakefile.toml" \
    || ! grep -q "\"rev\": \"$EXPECTED_MATHLIB_REV\"" "$BUILD/lake-manifest.json"; then
    log "lakefile.toml / lake-manifest.json 里的 mathlib rev 不是 $EXPECTED_MATHLIB_REV;拒绝构建。"
    return 2
  fi
  log "== 工具链 $tc,mathlib $rev,与预编译缓存一致"
  return 0
}

# 预检:只查 Mathlib 的 trace 是否仍然有效,绝不编译。失败就中止,免得 `lake build` 触发 Mathlib 重编。
preflight_mathlib() {
  local rc
  {
    printf '== %s 预检:lake build --no-build Mathlib(只查 trace,不编译)\n' "$(date -Is)"
    ( cd "$BUILD" && lake build --no-build Mathlib )
    rc=$?
    printf '== 预检退出码 %s\n' "$rc"
  } >> "$LOG" 2>&1
  if [[ "$rc" -ne 0 ]]; then
    log "预检失败:Mathlib 缓存与当前工具链 / 源码不一致。为避免触发 Mathlib 重编(数小时),已中止。"
    log "若确实要重编:在构建目录手动执行 lake build Mathlib。"
  fi
  return "$rc"
}

# lake_build [目标...]:在构建目录执行 lake build(不带目标 = 默认目标 MarkovUniqueness)。
lake_build() {
  local rc
  {
    printf '== %s cd %s && lake build %s\n' "$(date -Is)" "$BUILD" "$*"
    ( cd "$BUILD" && lake build "$@" )
    rc=$?
    printf '== lake build 退出码 %s\n' "$rc"
  } >> "$LOG" 2>&1
  return "$rc"
}

# do_build [目标...]:同步 → 核对 → 预检 → 构建。
do_build() {
  sync_src || { log "同步失败,放弃构建"; return 1; }
  check_pins || return 2
  preflight_mathlib || return 1
  lake_build "$@"
}

# 源码扫描:去掉 `--` 行注释后找禁止记号。命中返回 1。
scan_sources() {
  local f out hits=0
  log "== 源码扫描:$SRC 下 *.lean 的禁止记号(sorry / admit / axiom / native_decide)"
  while IFS= read -r -d '' f; do
    out="$(sed 's/--.*$//' "$f" | grep -nE "$FORBIDDEN_RE" || true)"
    if [[ -n "$out" ]]; then
      hits=1
      log "${f#"$SRC"/}:"
      log "$out"
    fi
  done < <(find "$SRC" -type f -name '*.lean' -print0 | sort -z)
  [[ "$hits" -eq 0 ]] && log "== 源码扫描:0 命中"
  return "$hits"
}

do_axioms() {
  local rc chk out used bad missing=0 t a
  do_build MarkovUniqueness ClusterAlgebras MarkovUnicity TauCeti PaperLib
  rc=$?
  [[ "$rc" -eq 0 ]] || return "$rc"
  mkdir -p "$EVIDENCE" || { log "无法创建 $EVIDENCE"; return 2; }
  out="$EVIDENCE/axioms-$(date +%F).txt"
  chk="$TMP/axioms-check-$$.lean"
  {
    printf 'import MarkovUniqueness\n'
    printf 'import ClusterAlgebras\n'
    printf 'import MarkovUnicity\n'
    printf 'import TauCeti\n'
    printf 'import PaperLib\n'
    for t in "${ROOT_THEOREMS[@]}"; do printf '#print axioms %s\n' "$t"; done
  } > "$chk"
  {
    printf '# MarkovUniqueness 公理检查\n'
    printf '# 时间: %s\n' "$(date -Is)"
    printf '# 构建目录: %s\n' "$BUILD"
    printf '# 工具链: %s\n' "$(tr -d '\n' < "$BUILD/lean-toolchain")"
    printf '# lean: %s\n' "$(cd "$BUILD" && lake env lean --version 2>&1 | head -n 1)"
    printf '# mathlib rev: %s\n' "$(git --no-optional-locks -C "$BUILD/.lake/packages/mathlib" rev-parse HEAD 2>&1)"
    printf '# 命令: (cd %s && lake env lean %s)\n' "$BUILD" "$chk"
    printf '# 根定理: %s\n\n' "${ROOT_THEOREMS[*]}"
    ( cd "$BUILD" && lake env lean "$chk" )
    rc=$?
    printf '\n# lake env lean 结束: %s,退出码: %s\n' "$(date -Is)" "$rc"
  } > "$out" 2>&1
  cat "$out" >> "$LOG"
  [[ "$rc" -eq 0 ]] || { log "公理检查脚本没有跑通(退出码 $rc),见 $out"; return 3; }

  for t in "${ROOT_THEOREMS[@]}"; do
    grep -q "^'$t'" "$out" || { log "根定理 $t 没有出现在公理输出里"; missing=1; }
  done
  # Lean 会把长名字的公理列表折行,先把整个文件并成一行再抽取,否则折行的声明会被漏检。
  used="$(tr '\n' ' ' < "$out" \
    | grep -o "'[^']*' depends on axioms: \[[^]]*\]" \
    | sed "s/^'[^']*' depends on axioms: \[//; s/\]$//" \
    | tr ',' '\n' | sed 's/^ *//; s/ *$//' | sort -u)"
  bad=""
  for a in $used; do
    case " $ALLOWED_AXIOMS " in *" $a "*) ;; *) bad="$bad $a" ;; esac
  done
  if [[ -n "$bad" ]]; then
    log "公理检查不合格:出现非标准公理:$bad(允许:$ALLOWED_AXIOMS)"
    return 3
  fi
  if [[ "$missing" -ne 0 ]]; then return 3; fi
  if [[ -z "$used" ]]; then
    log "== 公理检查合格:根定理不依赖任何公理(是允许集合的子集)"
  else
    log "== 公理检查合格:实际用到的公理 = [$(echo "$used" | tr '\n' ',' | sed 's/,$//; s/,/, /g')] ⊆ [$ALLOWED_AXIOMS]"
  fi
  log "== 公理输出已写入 $out"

  if ! scan_sources; then
    log "源码扫描发现禁止记号(见上);公理输出仍已写入 $out"
    return 4
  fi
  return 0
}

# do_check <文件>:对仓库内单个文件跑 lake env lean;不同步、不构建。
do_check() {
  local f="$1" abs real rc
  if [[ "$f" == /* ]]; then abs="$f"; else abs="$REPO/$f"; fi
  [[ -f "$abs" ]] || die "文件不存在:$abs"
  real="$(realpath "$abs")"
  case "$real" in
    "$REPO"/*) ;;
    *) die "文件不在仓库 $REPO 内:$real(临时文件请手动:cd $BUILD && lake env lean <文件>)" ;;
  esac
  {
    printf '== %s cd %s && lake env lean %s(不同步、不构建)\n' "$(date -Is)" "$BUILD" "$real"
    ( cd "$BUILD" && lake env lean "$real" )
    rc=$?
    printf '== lake env lean 退出码 %s\n' "$rc"
  } >> "$LOG" 2>&1
  return "$rc"
}

case "$MODE" in
  build)  do_build;                          finish $? ;;
  module) shift; do_build "$@";              finish $? ;;
  smoke)  do_build MarkovUniqueness.Smoke;   finish $? ;;
  axioms) do_axioms;                         finish $? ;;
  check)  do_check "$2";                     finish $? ;;
esac
