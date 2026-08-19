#!/usr/bin/env bash
# Print the elaborated statement of each declaration the paper attaches to the
# limit and convergence equations, so that each can be read against the
# equation it is supposed to state.
set -euo pipefail
cd "${1:-/Users/steveny/Projects/Intelligence_space}/formal"
lake env lean /dev/stdin <<'LEANEOF'
import IST

-- (26), (27)  structural invisibility, Section 6.3
#check @IST.prop_6_1

-- (36), (37)  the finite alignment window, Section 8.3
#check @IST.thm3_finite_alignment_window

-- (38)  dimensional impossibility, Section 8.4
#check @IST.thm4_dimensional_impossibility

-- (B.1), (B.2)  the spectral chain and the instantaneous growth rate
#check @IST.Divergence.spectral_chain
#check @IST.Divergence.telescoping_bound
#check @IST.Divergence.prop_B0

-- (D.2)  the dimension ratio tends to zero
#check @IST.HasDimensionGeneration.activeDimCount
LEANEOF
