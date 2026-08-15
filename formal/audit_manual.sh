#!/bin/bash
# ============================================================
# IST 验证报告核对 — 逐项手工命令
# ============================================================
# 以下命令按照报告的声称逐项核对。
# 在 IST 项目根目录下逐条运行。
# ============================================================

# ============================================================
# 核心声称 1: "0 Errors, 0 Sorry Warnings"
# ============================================================
# 最关键的声称。重新编译并检查输出。

lake build 2>&1 | tee /tmp/ist_build.log
echo "---"
echo "Errors:"
grep -ci "^error:" /tmp/ist_build.log
echo "Sorry warnings:"
grep -c "declaration uses 'sorry'" /tmp/ist_build.log

# ============================================================
# 核心声称 2: "27 source files, 4312 lines"
# ============================================================

find IST -name "*.lean" | wc -l
find IST -name "*.lean" -exec cat {} + | wc -l

# ============================================================
# 核心声称 3: "Core chain (14 files) all sorry-free"
# ============================================================
# 这是最重要的声称：核心证明链没有任何 sorry。
# 注意：需要排除注释中的 sorry（如 "no sorry" 或 "-- sorry"）

for f in \
    IST/SelfActingCone.lean \
    IST/Cascade/Stage1.lean \
    IST/Cascade/Stage2.lean \
    IST/Cascade/Stage3.lean \
    IST/Divergence/PropB0.lean \
    IST/Divergence/PropB1.lean \
    IST/Divergence/PropB2.lean \
    IST/PhaseTransition.lean \
    IST/Invisibility.lean \
    IST/AlignmentWindow.lean \
    IST/DimensionalImpossibility.lean \
    IST/Hierarchy.lean \
    IST/HilbertIncompatibility.lean \
    IST/CMO.lean; do
    if [ -f "$f" ]; then
        # grep sorry 但排除注释行
        count=$(grep -v "^\s*--" "$f" | grep -c "\bsorry\b" || echo 0)
        printf "%-45s %d sorry\n" "$f" "$count"
    else
        printf "%-45s MISSING\n" "$f"
    fi
done

# ============================================================
# 核心声称 4: "14 core IST axioms"
# ============================================================
# 报告说有 14 个核心 IST 公理。列出所有 class field 来核对。

echo "=== AxiomGroupI fields ==="
grep "^\s*[a-z].*:" IST/AxiomGroupI.lean | grep -v "import\|open\|--\|namespace"

echo "=== AxiomGroupII fields ==="
grep "^\s*[a-z].*:" IST/AxiomGroupII.lean | grep -v "import\|open\|--\|namespace"

echo "=== AxiomGroupIII fields ==="
grep "^\s*[a-z].*:" IST/AxiomGroupIII.lean | grep -v "import\|open\|--\|namespace"

echo "=== AxiomGroupIV fields ==="
grep "^\s*[a-z].*:" IST/AxiomGroupIV.lean | grep -v "import\|open\|--\|namespace"

echo "=== DimensionGeneration fields ==="
grep "^\s*[a-z].*:" IST/DimensionGeneration.lean 2>/dev/null | grep -v "import\|open\|--\|namespace"

# ============================================================
# 核心声称 5: "6 external result axioms"
# ============================================================
# 报告说有 6 个外部结果公理（Wigner, Post, Bernstein-Vazirani 等）

echo "=== All file-level axiom declarations ==="
grep -rn "^axiom " IST/ --include="*.lean"

# ============================================================
# 核心声称 6: "ScalarModel sorry-free"
# ============================================================
# 标量模型应该是完全 sorry-free 的一致性证明。

echo "=== ScalarModel sorry check ==="
grep -v "^\s*--" IST/ConcreteModels/ScalarModel.lean | grep -n "\bsorry\b"
echo "Exit code: $? (1 = no sorry found = GOOD)"

# ============================================================
# 核心声称 7: "Isotropic MultiDim sorry-free"
# ============================================================
# 各向同性多维模型也应该是 sorry-free。

echo "=== Isotropic MultiDim sorry check ==="
find IST -name "*sotropic*" -exec echo "File: {}" \; -exec grep -n "\bsorry\b" {} \;

# ============================================================
# 核心声称 8: "ForwardComplete removed from SelfActingCone"
# ============================================================
# 报告声称前向完备性已从 typeclass 中移除。

echo "=== ForwardComplete in SelfActingCone ==="
grep -n "ForwardComplete\|forward_complete\|forwardComplete" IST/SelfActingCone.lean
echo "Exit code: $? (1 = not found = GOOD)"

# ============================================================
# 核心声称 9: "8 isotropy axioms with counterexamples"
# ============================================================
# 报告声称多维模型有 8 个各向同性公理，每个都有反例文档。

echo "=== MultiDim axiom declarations ==="
grep -n "^axiom " IST/ConcreteModels/MultiDimModel.lean

echo "=== Counterexample documentation ==="
grep -n -i "counterexample\|counter-example\|fails for\|does not hold" IST/ConcreteModels/MultiDimModel.lean | head -15

# ============================================================
# 核心声称 10: "K=2 in quasi-metric"
# ============================================================
# 准三角不等式常数应该是 K=2，不是 K=1+η。

echo "=== K=2 references ==="
grep -rn "K.*2\|two\|quasi.*triangle" IST/ConcreteModels/ScalarModel.lean | head -10

echo "=== K=1+eta should NOT appear ==="
grep -rn "1 + eta\|1+eta\|one_add_eta" IST/ --include="*.lean"
echo "Exit code: $? (1 = not found = GOOD)"

# ============================================================
# 核心声称 11: "Import isolation"
# ============================================================
# 核心链不应该 import ConcreteModels。

echo "=== Import isolation ==="
grep -r "import IST.ConcreteModels" \
    IST/SelfActingCone.lean \
    IST/Cascade/*.lean \
    IST/Divergence/*.lean \
    IST/PhaseTransition.lean \
    IST/Invisibility.lean \
    IST/AlignmentWindow.lean \
    IST/DimensionalImpossibility.lean \
    IST/Hierarchy.lean \
    IST/HilbertIncompatibility.lean \
    IST/CMO.lean 2>/dev/null
echo "Exit code: $? (1 = no violations = GOOD)"

# ============================================================
# 核心声称 12: "#print axioms 验证"
# ============================================================
# 最终的原子级验证：确认定理只依赖预期的公理。
# 这需要交互式 Lean，创建一个临时文件来检查。

cat > /tmp/ist_axiom_check.lean << 'EOF'
import IST

-- Core chain theorems: should depend only on IST axioms + propext/choice/quot
#print axioms IST.PhaseTransition.thm1_subcritical
#print axioms IST.Divergence.PropB0.prop_B0
#print axioms IST.AlignmentWindow.thm2_finite_alignment
#print axioms IST.DimensionalImpossibility.thm3_dimensional_impossibility
#print axioms IST.HilbertIncompatibility.thmG1_hilbert_incompatibility
#print axioms IST.Invisibility.prop_6_1

-- Concrete models: should add only model-specific axioms
-- #print axioms IST.ConcreteModels.ScalarModel.scalarSAC
EOF

echo "=== #print axioms check ==="
echo "Run: lake env lean /tmp/ist_axiom_check.lean"
echo "(Examine output manually: should show only IST axioms + propext/choice/quot)"
echo ""
echo "NOTE: The exact theorem names may differ from above."
echo "      Find actual names with:"
echo "      grep -rn '^theorem\|^lemma' IST/PhaseTransition.lean"
echo "      grep -rn '^theorem\|^lemma' IST/Divergence/PropB0.lean"
echo "      etc."

# ============================================================
# 核心声称 13: "Matrix model uses CFC"
# ============================================================

echo "=== Matrix model CFC usage ==="
grep -n "CFC\|continuous.*functional\|cfcHom\|rpow" IST/ConcreteModels/MatrixModel.lean 2>/dev/null | head -10

# ============================================================
# 核心声称 14: "subcritical_rho_pos lemma"
# ============================================================
# 报告声称这是 Theorem 1(a) 的关键引理。

echo "=== subcritical_rho_pos ==="
grep -rn "subcritical_rho_pos\|subcriticalRhoPos" IST/ --include="*.lean" | head -5

# ============================================================
# 汇总
# ============================================================
echo ""
echo "============================================================"
echo "手工核对完成。关键检查项："
echo "  1. lake build: 0 errors, 0 sorry warnings"
echo "  2. 核心链 14 文件全部 0 sorry"
echo "  3. ScalarModel.lean 0 sorry"
echo "  4. ForwardComplete 不在 SelfActingCone 中"
echo "  5. K=2 (非 K=1+eta)"
echo "  6. Import 隔离: 核心链不引用 ConcreteModels"
echo "  7. #print axioms: 只有预期公理"
echo "============================================================"
