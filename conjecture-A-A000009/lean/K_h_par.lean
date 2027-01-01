import KDefs

namespace A9

set_option maxRecDepth 100000
set_option profiler true
set_option profiler.threshold 200

theorem h_par : 0 < pT ∧ pT ≤ (pK + 1) * (pK + 1) ∧ 1 + (2 * pK + 1) * (2 ^ ph - 1) < 2 ^ pb ∧
    pT ≤ 2 ^ pk ∧ ph ≤ pb ∧ smallIdx.length = 147 ∧ 48 ≤ pT ∧
    (expsPos pT pK).all (· < 2 ^ pk) ∧ (expsNeg pT pK).all (· < 2 ^ pk) ∧
    (expsPos ((pT + 1) / 2) pK).all (· < 2 ^ pk) ∧ (expsNeg ((pT + 1) / 2) pK).all (· < 2 ^ pk) ∧
    (baseIdx ++ tsIdx).all (fun m ↦ 0 < m && m < pT) ∧
    smallIdx.flatten.all (fun m ↦ 0 < m && m < 48) := by decide +kernel

end A9
