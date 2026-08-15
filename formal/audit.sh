#!/bin/bash
# ============================================================
# IST Lean 4 Verification Report — Independent Audit Script
# ============================================================
# Run this script from the IST project root directory.
# It checks every major claim in the verification report.
# Output: PASS / FAIL for each claim.
#
# Usage:
#   cd /path/to/IST
#   chmod +x audit.sh
#   bash audit.sh 2>&1 | tee audit_results.txt
# ============================================================

set -e

RED='\033[0;31m'
GREEN='\033[0;32m'
YELLOW='\033[0;33m'
NC='\033[0m'

pass_count=0
fail_count=0
warn_count=0

check() {
    local label="$1"
    local expected="$2"
    local actual="$3"
    if [ "$expected" = "$actual" ]; then
        echo -e "${GREEN}[PASS]${NC} $label (expected=$expected, actual=$actual)"
        pass_count=$((pass_count + 1))
    else
        echo -e "${RED}[FAIL]${NC} $label (expected=$expected, actual=$actual)"
        fail_count=$((fail_count + 1))
    fi
}

check_ge() {
    local label="$1"
    local min="$2"
    local actual="$3"
    if [ "$actual" -ge "$min" ] 2>/dev/null; then
        echo -e "${GREEN}[PASS]${NC} $label (min=$min, actual=$actual)"
        pass_count=$((pass_count + 1))
    else
        echo -e "${RED}[FAIL]${NC} $label (min=$min, actual=$actual)"
        fail_count=$((fail_count + 1))
    fi
}

warn() {
    local label="$1"
    local detail="$2"
    echo -e "${YELLOW}[WARN]${NC} $label: $detail"
    warn_count=$((warn_count + 1))
}

echo "============================================================"
echo "IST Formal Verification Report — Independent Audit"
echo "Date: $(date)"
echo "Directory: $(pwd)"
echo "============================================================"
echo ""

# ============================================================
# SECTION A: BUILD VERIFICATION
# ============================================================
echo "=== A. BUILD VERIFICATION ==="
echo ""

# A1: Lean version
echo "A1. Lean toolchain version"
lean_ver=$(lean --version 2>&1 | head -1)
echo "    $lean_ver"
echo ""

# A2: Full build — capture output
echo "A2. Full build (lake build)..."
echo "    Running lake build..."
build_log=$(mktemp)
lake build > "$build_log" 2>&1 || true

# A3: Error count
error_count=$(grep -ci "^error\|error:" "$build_log" 2>/dev/null || echo 0)
# Filter out non-fatal "error" mentions (e.g., in messages about leanpkg)
real_errors=$(grep -c "^error:" "$build_log" 2>/dev/null || echo 0)
check "A3: Build errors" "0" "$real_errors"

# A4: Sorry warnings
sorry_warnings=$(grep -c "declaration uses 'sorry'" "$build_log" 2>/dev/null || echo 0)
check "A4: Sorry warnings" "0" "$sorry_warnings"

# A5: Successful jobs
job_count=$(grep -c "Built\|Compiling" "$build_log" 2>/dev/null || echo "?")
echo -e "    [INFO] Build jobs: $job_count"
echo ""

# ============================================================
# SECTION B: CODE METRICS
# ============================================================
echo "=== B. CODE METRICS ==="
echo ""

# B1: File count
file_count=$(find IST -name "*.lean" | wc -l | tr -d ' ')
check "B1: Source files" "27" "$file_count"

# B2: Total lines
total_lines=$(find IST -name "*.lean" -exec cat {} + | wc -l | tr -d ' ')
check_ge "B2: Total lines (report: 4312)" "4000" "$total_lines"
echo "    Actual line count: $total_lines"

# B3: Theorem + lemma count
thm_count=$(grep -rc "^theorem \|^lemma " IST/ --include="*.lean" 2>/dev/null | awk -F: '{s+=$2} END {print s}')
echo -e "    [INFO] Theorem/lemma count: $thm_count"

# B4: List all files
echo ""
echo "B4. Complete file listing:"
find IST -name "*.lean" | sort | while read f; do
    lines=$(wc -l < "$f" | tr -d ' ')
    sorries=$(grep -c "sorry" "$f" 2>/dev/null || echo 0)
    echo "    $f: ${lines} lines, ${sorries} sorry"
done
echo ""

# ============================================================
# SECTION C: SORRY ANALYSIS
# ============================================================
echo "=== C. SORRY ANALYSIS ==="
echo ""

# C1: Total sorry count in source
total_sorry=$(grep -r "sorry" IST/ --include="*.lean" | grep -v "^.*:.*--.*sorry" | grep -v "no sorry" | wc -l | tr -d ' ')
echo -e "    [INFO] Total sorry occurrences (including comments): $total_sorry"

# C2: Actual sorry in proof terms (not in comments or strings)
code_sorry=$(grep -rn " sorry\b\|:= sorry\|by sorry\|; sorry\|\bsorry$" IST/ --include="*.lean" | grep -v "^.*:.*--" | grep -v "FULLY PROVED" | grep -v "no sorry" | wc -l | tr -d ' ')
echo -e "    [INFO] Sorry in proof terms (heuristic): $code_sorry"

# C3: Core chain files — must be sorry-free
echo ""
echo "C3. Core chain sorry-free check:"
core_files=(
    "IST/SelfActingCone.lean"
    "IST/Cascade/Stage1.lean"
    "IST/Cascade/Stage2.lean"
    "IST/Cascade/Stage3.lean"
    "IST/Divergence/PropB0.lean"
    "IST/Divergence/PropB1.lean"
    "IST/Divergence/PropB2.lean"
    "IST/PhaseTransition.lean"
    "IST/Invisibility.lean"
    "IST/AlignmentWindow.lean"
    "IST/DimensionalImpossibility.lean"
    "IST/Hierarchy.lean"
    "IST/HilbertIncompatibility.lean"
    "IST/CMO.lean"
)
core_sorry_total=0
for f in "${core_files[@]}"; do
    if [ -f "$f" ]; then
        # Count sorry NOT in comments
        s=$(grep -c " sorry\b\|:= sorry\|by sorry" "$f" 2>/dev/null || echo 0)
        # Subtract comment lines
        s_comment=$(grep " sorry" "$f" 2>/dev/null | grep -c "\-\-" || echo 0)
        s_real=$((s - s_comment))
        if [ "$s_real" -le 0 ]; then s_real=0; fi
        if [ "$s_real" -eq 0 ]; then
            echo -e "    ${GREEN}[PASS]${NC} $f: 0 sorry"
            pass_count=$((pass_count + 1))
        else
            echo -e "    ${RED}[FAIL]${NC} $f: $s_real sorry"
            fail_count=$((fail_count + 1))
            grep -n "sorry" "$f" | grep -v "\-\-.*sorry" | head -5
        fi
        core_sorry_total=$((core_sorry_total + s_real))
    else
        echo -e "    ${RED}[FAIL]${NC} $f: FILE NOT FOUND"
        fail_count=$((fail_count + 1))
    fi
done
echo "    Core chain total sorry: $core_sorry_total"
echo ""

# C4: Sorry isolation — no core file imports ConcreteModels
echo "C4. Import isolation (core chain must not import ConcreteModels):"
isolation_violations=$(grep -r "import IST.ConcreteModels" IST/SelfActingCone.lean IST/Cascade/*.lean IST/Divergence/*.lean IST/PhaseTransition.lean IST/Invisibility.lean IST/AlignmentWindow.lean IST/DimensionalImpossibility.lean IST/Hierarchy.lean IST/HilbertIncompatibility.lean 2>/dev/null | wc -l | tr -d ' ')
check "C4: Import isolation violations" "0" "$isolation_violations"
echo ""

# ============================================================
# SECTION D: AXIOM INVENTORY
# ============================================================
echo "=== D. AXIOM INVENTORY ==="
echo ""

# D1: Count file-level axiom declarations
echo "D1. File-level axiom declarations:"
axiom_count=$(grep -rn "^axiom " IST/ --include="*.lean" | wc -l | tr -d ' ')
echo "    Total file-level axioms: $axiom_count"
echo "    Report claims: 17"
echo "    Listing:"
grep -rn "^axiom " IST/ --include="*.lean" | while read line; do
    echo "      $line"
done
echo ""

# D2: #print axioms check on key theorems
echo "D2. Axiom dependency check (via grep for 'axiom' keyword in non-ConcreteModels):"
non_model_axioms=$(grep -rn "^axiom " IST/ --include="*.lean" | grep -v "ConcreteModels" | wc -l | tr -d ' ')
echo "    Non-model axiom declarations: $non_model_axioms"
echo ""

# ============================================================
# SECTION E: MATHEMATICAL DISCOVERIES VERIFICATION
# ============================================================
echo "=== E. MATHEMATICAL DISCOVERIES ==="
echo ""

# E1: K=2 — check that K=2 appears in quasi-metric proof
echo "E1. K=2 quasi-triangle inequality:"
k2_refs=$(grep -rn "K.*=.*2\|quasi_triangle_K2\|qtri.*two\|two_mul" IST/ --include="*.lean" | grep -vi "comment\|--" | wc -l | tr -d ' ')
echo "    K=2 references in code: $k2_refs"
grep -rn "K.*=.*2\|quasi_triangle" IST/ --include="*.lean" | grep -v "\-\-" | head -5
echo ""

# E2: ForwardComplete removed/absent from SelfActingCone
echo "E2. ForwardComplete axiom status:"
fc_in_selfacting=$(grep -c "ForwardComplete\|forward_complete" IST/SelfActingCone.lean 2>/dev/null || echo 0)
echo "    ForwardComplete references in SelfActingCone.lean: $fc_in_selfacting"
fc_anywhere=$(grep -rn "ForwardComplete\|forward_complete" IST/ --include="*.lean" 2>/dev/null | wc -l | tr -d ' ')
echo "    ForwardComplete references total: $fc_anywhere"
if [ "$fc_in_selfacting" -eq 0 ]; then
    echo -e "    ${GREEN}[PASS]${NC} ForwardComplete not in SelfActingCone typeclass"
    pass_count=$((pass_count + 1))
else
    warn "E2" "ForwardComplete still in SelfActingCone — check if it was removed as claimed"
fi
echo ""

# E3: Isotropy axioms in MultiDim
echo "E3. Isotropy axioms in MultiDim model:"
isotropy_axioms=$(grep -c "^axiom \|axiom " IST/ConcreteModels/MultiDimModel.lean 2>/dev/null || echo 0)
echo "    Axiom declarations in MultiDimModel: $isotropy_axioms"
echo "    Report claims: 8 isotropy axioms"
grep -n "^axiom " IST/ConcreteModels/MultiDimModel.lean 2>/dev/null | head -10
echo ""

# E4: Axiom II.4 as equality
echo "E4. Axiom II.4 spectral attainment as equality:"
grep -rn "spectral_attainment\|spectralAttainment" IST/ --include="*.lean" | head -5
echo ""

# ============================================================
# SECTION F: CONCRETE MODELS
# ============================================================
echo "=== F. CONCRETE MODELS ==="
echo ""

# F1: Scalar model sorry count
echo "F1. Scalar model (ScalarModel.lean):"
if [ -f "IST/ConcreteModels/ScalarModel.lean" ]; then
    scalar_sorry=$(grep -c " sorry\b\|:= sorry\|by sorry" IST/ConcreteModels/ScalarModel.lean 2>/dev/null || echo 0)
    scalar_sorry_comment=$(grep " sorry" IST/ConcreteModels/ScalarModel.lean 2>/dev/null | grep -c "\-\-" || echo 0)
    scalar_real=$((scalar_sorry - scalar_sorry_comment))
    if [ "$scalar_real" -le 0 ]; then scalar_real=0; fi
    check "F1: ScalarModel sorry-free" "0" "$scalar_real"
else
    echo -e "    ${RED}[FAIL]${NC} ScalarModel.lean not found"
    fail_count=$((fail_count + 1))
fi

# F2: Isotropic MultiDim sorry count
echo "F2. Isotropic MultiDim model:"
iso_file=$(find IST -name "*Isotropic*" -o -name "*isotropic*" 2>/dev/null | head -1)
if [ -n "$iso_file" ]; then
    iso_sorry=$(grep -c " sorry\b\|:= sorry\|by sorry" "$iso_file" 2>/dev/null || echo 0)
    iso_sorry_comment=$(grep " sorry" "$iso_file" 2>/dev/null | grep -c "\-\-" || echo 0)
    iso_real=$((iso_sorry - iso_sorry_comment))
    if [ "$iso_real" -le 0 ]; then iso_real=0; fi
    check "F2: IsotropicMultiDim sorry-free" "0" "$iso_real"
    echo "    File: $iso_file"
else
    echo -e "    ${YELLOW}[WARN]${NC} No isotropic model file found"
    warn_count=$((warn_count + 1))
fi

# F3: Matrix model
echo "F3. Matrix model:"
matrix_file=$(find IST -name "*Matrix*" -o -name "*matrix*" 2>/dev/null | grep -i "model\|matrix" | head -1)
if [ -n "$matrix_file" ]; then
    matrix_axioms=$(grep -c "^axiom " "$matrix_file" 2>/dev/null || echo 0)
    echo "    Matrix model file: $matrix_file"
    echo "    Axiom declarations: $matrix_axioms (report claims 3)"
else
    echo -e "    ${YELLOW}[WARN]${NC} No matrix model file found"
    warn_count=$((warn_count + 1))
fi
echo ""

# ============================================================
# SECTION G: PROOF CHAIN INTEGRITY
# ============================================================
echo "=== G. PROOF CHAIN INTEGRITY ==="
echo ""

# G1: Check that key theorems exist
echo "G1. Key theorem existence:"
key_theorems=(
    "thm1_subcritical:PhaseTransition"
    "thm1_supercritical:PhaseTransition"
    "thm2_finite_alignment:AlignmentWindow"
    "thm3_dimensional_impossibility:DimensionalImpossibility"
    "thmG1_hilbert_incompatibility:HilbertIncompatibility"
    "prop_B0:PropB0"
    "prop_6_1:Invisibility"
    "subcritical_rho_pos:PhaseTransition"
)
for entry in "${key_theorems[@]}"; do
    name="${entry%%:*}"
    file_hint="${entry##*:}"
    found=$(grep -rn "theorem.*$name\|lemma.*$name" IST/ --include="*.lean" 2>/dev/null | wc -l | tr -d ' ')
    if [ "$found" -ge 1 ]; then
        echo -e "    ${GREEN}[PASS]${NC} $name found ($found occurrences)"
        pass_count=$((pass_count + 1))
    else
        # Try case-insensitive or partial match
        found2=$(grep -rni "$name" IST/ --include="*.lean" 2>/dev/null | grep "theorem\|lemma" | wc -l | tr -d ' ')
        if [ "$found2" -ge 1 ]; then
            echo -e "    ${YELLOW}[WARN]${NC} $name: found with fuzzy match ($found2)"
            warn_count=$((warn_count + 1))
        else
            echo -e "    ${RED}[FAIL]${NC} $name: NOT FOUND"
            fail_count=$((fail_count + 1))
        fi
    fi
done
echo ""

# G2: #print axioms on key theorems (if lean is available interactively)
echo "G2. Axiom dependency audit (manual step):"
echo "    Run these commands in Lean to verify no unexpected axioms:"
echo ""
echo "    #print axioms IST.PhaseTransition.thm1_subcritical"
echo "    #print axioms IST.Divergence.PropB0.prop_B0"
echo "    #print axioms IST.HilbertIncompatibility.thmG1_hilbert_incompatibility"
echo "    #print axioms IST.ConcreteModels.ScalarModel.scalarSAC"
echo ""
echo "    Expected: only propext, Classical.choice, Quot.sound"
echo "    plus the 14 core IST axioms (for core chain theorems)"
echo "    or 14 + model axioms (for concrete model instances)"
echo ""

# ============================================================
# SECTION H: COUNTEREXAMPLE DOCUMENTATION
# ============================================================
echo "=== H. COUNTEREXAMPLE DOCUMENTATION ==="
echo ""
echo "H1. Counterexample comments in MultiDimModel:"
ce_count=$(grep -ci "counterexample\|counter.example" IST/ConcreteModels/MultiDimModel.lean 2>/dev/null || echo 0)
echo "    Counterexample references: $ce_count"
echo ""

# ============================================================
# SUMMARY
# ============================================================
echo ""
echo "============================================================"
echo "AUDIT SUMMARY"
echo "============================================================"
echo -e "  ${GREEN}PASS${NC}: $pass_count"
echo -e "  ${RED}FAIL${NC}: $fail_count"
echo -e "  ${YELLOW}WARN${NC}: $warn_count"
echo ""
if [ "$fail_count" -eq 0 ]; then
    echo -e "  ${GREEN}ALL CRITICAL CHECKS PASSED${NC}"
else
    echo -e "  ${RED}$fail_count CRITICAL CHECKS FAILED — REVIEW REQUIRED${NC}"
fi
echo "============================================================"
echo ""
echo "Build log saved to: $build_log"
echo "To view: cat $build_log"

rm -f "$build_log"
