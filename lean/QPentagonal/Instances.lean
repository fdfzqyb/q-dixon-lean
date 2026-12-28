import QPentagonal.Dixon

/-!
# Machine-checked instances of Theorems A and B

Each statement below holds for every field `K`, every `q` that is not a root of unity and
every `z ≠ 0`; it is proved by expanding the finite sums and clearing denominators.
These certify that the general statements `ThmA`, `ThmB` are correctly transcribed.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

lemma sum_Icc_neg (f : ℤ → K) (R : ℕ) :
    ∑ j ∈ Icc (-(R : ℤ)) R, f j = ∑ i ∈ range (2 * R + 1), f ((i : ℤ) - R) := by
  have e : Icc (-(R : ℤ)) R = (range (2 * R + 1)).map
      ⟨fun i : ℕ => (i : ℤ) - R, fun x y h => by simpa using h⟩ := by
    ext j; simp only [mem_Icc, mem_map, mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨(j + R).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [e, Finset.sum_map]; rfl

lemma qfac1 (q : K) : qfac q 1 = 1 - q := by
  rw [show (1:ℕ) = 0 + 1 from rfl, qfac_succ]; simp
lemma qfac2 (q : K) : qfac q 2 = (1 - q) * (1 - q ^ 2) := by
  rw [show (2:ℕ) = 1 + 1 from rfl, qfac_succ, qfac1]
lemma qfac3 (q : K) : qfac q 3 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) := by
  rw [show (3:ℕ) = 2 + 1 from rfl, qfac_succ, qfac2]
lemma qfac4 (q : K) : qfac q 4 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) := by
  rw [show (4:ℕ) = 3 + 1 from rfl, qfac_succ, qfac3]
lemma qfac5 (q : K) :
    qfac q 5 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) := by
  rw [show (5:ℕ) = 4 + 1 from rfl, qfac_succ, qfac4]
lemma qfac6 (q : K) :
    qfac q 6 = (1 - q) * (1 - q ^ 2) * (1 - q ^ 3) * (1 - q ^ 4) * (1 - q ^ 5) * (1 - q ^ 6) := by
  rw [show (6:ℕ) = 5 + 1 from rfl, qfac_succ, qfac5]

/-- Expand a concrete instance and clear denominators. -/
macro "dixon_inst" hq:term : tactic => `(tactic| (
  have h1 := one_sub_pow_ne_zero $hq (n := 1) (by norm_num)
  have h2 := one_sub_pow_ne_zero $hq (n := 2) (by norm_num)
  have h3 := one_sub_pow_ne_zero $hq (n := 3) (by norm_num)
  have h4 := one_sub_pow_ne_zero $hq (n := 4) (by norm_num)
  have h5 := one_sub_pow_ne_zero $hq (n := 5) (by norm_num)
  have h6 := one_sub_pow_ne_zero $hq (n := 6) (by norm_num)
  simp only [pow_one] at h1
  rw [dixonSum, sum_Icc_neg]
  simp only [rhsA, rhsB, phi, min_self, Nat.reduceAdd, show min 1 2 = 1 from rfl, show min 2 2 = 2 from rfl, show min 1 1 = 1 from rfl]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [pw, qbinZ, Int.reduceToNat]
  simp only [show Int.toNat 1 = 1 from rfl, show Int.toNat 2 = 2 from rfl,
    show Int.toNat 3 = 3 from rfl, show Int.toNat 4 = 4 from rfl,
    qfac1, qfac2, qfac3, qfac4, qfac5, qfac6, qPoch] at *
  norm_num
  try simp only [qfac1, qfac2, qfac3, qfac4, qfac5, qfac6] at *
  field_simp
  ring))

theorem thmA_111 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (1 + 1 + 1 + 1) 1 1 1 0 0 0 = rhsA q z 1 1 1 := by dixon_inst hq

theorem thmA_112 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (1 + 1 + 2 + 1) 1 1 2 0 0 0 = rhsA q z 1 1 2 := by dixon_inst hq

theorem thmA_122 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (1 + 2 + 2 + 1) 1 2 2 0 0 0 = rhsA q z 1 2 2 := by dixon_inst hq

theorem thmA_222 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (2 + 2 + 2 + 1) 2 2 2 0 0 0 = rhsA q z 2 2 2 := by dixon_inst hq

theorem thmB_111 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (1 + 1 + 1 + 1) 1 1 1 1 1 1 = rhsB q z 1 1 1 := by dixon_inst hq

theorem thmB_112 {q : K} (hq : NotRootOfUnity q) {z : K} (hz : z ≠ 0) :
    dixonSum q z (1 + 1 + 2 + 1) 1 1 2 1 1 1 = rhsB q z 1 1 2 := by dixon_inst hq

end QPent
