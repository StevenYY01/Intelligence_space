# IST: Intelligence Space Theory — Lean 4 Formal Verification

Formal verification of "On the Mathematical Structure of Intelligence Space:
A Self-Acting Quasi-Metric Framework" (v4.5) by Yong Yang.

Coverage: 79/84 equations (94.0%), 50 formal results across 7 dependency layers.

---

## Local Setup (One-Time)

### Step 1: Install Lean 4 via elan

```bash
# Linux / macOS
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
source ~/.elan/env
lean --version
```

### Step 2: Extract and enter the project

```bash
tar xzf IST_lean4_project.tar.gz
cd IST
```

### Step 3: Fetch Mathlib (first time only, ~10-20 min)

```bash
lake exe cache get    # downloads pre-compiled Mathlib (FAST)
```

### Step 4: Build

```bash
lake build
```

Expected: `sorry` warnings (proofs to fill). Should compile without errors.

---

## IDE Setup (recommended)

VS Code + extension `leanprover.lean4`. Open the `IST` folder.
The Lean InfoView panel shows proof state interactively.

---

## Proof Development Workflow

1. Open a file with `sorry` (recommended order below)
2. Read the proof strategy comment above the `sorry`
3. Replace `sorry` with tactic proof
4. Verify: `lake env lean IST/FileName.lean`

Recommended order:
1. `Cascade/Stage1.lean`
2. `Cascade/Stage2.lean`
3. `Cascade/Stage3.lean`
4. `Divergence/PropB0.lean` (hardest)
5. `PhaseTransition.lean` (Theorem 1a)
6. `ConcreteModels/ScalarModel.lean` (consistency proof)

Count remaining sorries: `grep -r "sorry" IST/ --include="*.lean" | wc -l`
