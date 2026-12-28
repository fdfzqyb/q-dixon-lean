import QPentagonal.Basic

/-!
# Pentagonal-weighted Dixon sums

`dixonSum q z R a b c da db dc` is
`∑_{|j| ≤ R} (-1)^j q^{j(3j-1)/2} z^j [a+b+db, a+j] [b+c+dc, b+j] [c+a+da, c+j]`.

* `ThmA` : the z-deformed q-Dixon identity (Theorem A of the paper), stated as a `Prop`.
* `ThmB` : the half-integer-centred version (Theorem B), stated as a `Prop`.
* `reduction_001`, `reduction_011` : the mixed-shift sums reduce to the pure ones
  (Theorem C, proved unconditionally).
* `thmC_i`, `thmC_ii` : the closed forms of Theorem C, derived from `ThmA` / `ThmB`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- The pentagonal weight `(-1)^j q^{j(3j-1)/2}`. -/
noncomputable def pw (q : K) (j : ℤ) : K := (-1 : K) ^ j.natAbs * q ^ (j * (3 * j - 1) / 2)

/-- The general shifted Dixon sum, summed over `-R ≤ j ≤ R`. -/
noncomputable def dixonSum (q z : K) (R a b c da db dc : ℕ) : K :=
  ∑ j ∈ Icc (-(R : ℤ)) R,
    pw q j * z ^ j * qbinZ q (a + b + db) ((a : ℤ) + j) * qbinZ q (b + c + dc) ((b : ℤ) + j)
      * qbinZ q (c + a + da) ((c : ℤ) + j)

/-- Askey–Wilson type basis `φ_m(z) = (z;q)_m (q/z;q)_m`. -/
def phi (q z : K) (m : ℕ) : K := qPoch z q m * qPoch (q / z) q m

/-- Right-hand side of Theorem A. -/
noncomputable def rhsA (q z : K) (a b c : ℕ) : K :=
  ∑ m ∈ range (min a (min b c) + 1),
    q ^ (m ^ 2) * (qfac q (a + b + c - m) /
      (qfac q (2 * m) * qfac q (a - m) * qfac q (b - m) * qfac q (c - m))) * phi q z m

/-- Right-hand side of Theorem B. -/
noncomputable def rhsB (q z : K) (a b c : ℕ) : K :=
  (1 - q * z) * ∑ m ∈ range (min a (min b c) + 1),
    q ^ (m * (m + 1)) * (qfac q (a + b + c + 1 - m) /
      (qfac q (2 * m + 1) * qfac q (a - m) * qfac q (b - m) * qfac q (c - m)))
      * (qPoch (q ^ 2 * z) q m * qPoch (1 / z) q m)

/-- Theorem A (z-deformed q-Dixon identity), as a proposition about `q`. -/
def ThmA (q : K) : Prop :=
  ∀ z : K, z ≠ 0 → ∀ a b c : ℕ, dixonSum q z (a + b + c + 1) a b c 0 0 0 = rhsA q z a b c

/-- Theorem B (half-integer centre), as a proposition about `q`. -/
def ThmB (q : K) : Prop :=
  ∀ z : K, z ≠ 0 → ∀ a b c : ℕ, dixonSum q z (a + b + c + 1) a b c 1 1 1 = rhsB q z a b c

/-! ### Independence of the summation range -/

lemma dixonSum_range (q z : K) {R : ℕ} (a b c da db dc : ℕ) (hdc : dc ≤ 1)
    (hR : a + b + c + 1 ≤ R) :
    dixonSum q z R a b c da db dc = dixonSum q z (a + b + c + 1) a b c da db dc := by
  unfold dixonSum
  symm
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; constructor <;> omega
  · intro j hj hj'
    simp only [Finset.mem_Icc, not_and_or, not_le] at hj hj'
    rcases hj' with h | h
    · rw [qbinZ_of_neg (k := (a : ℤ) + j) (by omega)]; ring
    · rw [qbinZ_of_gt (n := b + c + dc) (k := (b : ℤ) + j) (by push_cast; omega)]; ring

/-! ### Theorem C: reduction of the mixed shifts -/

/-- Pattern `(0,0,1)` reduces to Theorem A's sum at `(a,b,c+1)` evaluated at `z` and `qz`. -/
theorem reduction_001 {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (z : K) (R a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z R a b c 0 0 1
      = dixonSum q z R a b (c + 1) 0 0 0 - q ^ (c + 1) * dixonSum q (q * z) R a b (c + 1) 0 0 0 := by
  unfold dixonSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hab : a + b + 0 = a + b := rfl
  have h1 : b + (c + 1) + 0 = b + c + 1 := by ring
  have h2 : c + 1 + a + 0 = c + a + 1 := by ring
  have h3 : ((c + 1 : ℕ) : ℤ) + j = ((c : ℤ) + j) + 1 := by push_cast; ring
  rw [h1, h2, h3]
  have key := absorb_bottom hq (c + a) ((c : ℤ) + j)
  have e1 : q ^ (c + a + 1) = q ^ (a + c + 1) := by ring_nf
  have e2 : (q * z) ^ j = q ^ j * z ^ j := mul_zpow q z j
  have e3 : q ^ (c + 1) * q ^ j = q ^ ((c : ℤ) + j + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ hq0]; congr 1
  rw [e1] at key
  simp only [add_zero]
  rw [e2]
  have : (1 - q ^ (a + c + 1)) *
      (pw q j * z ^ j * qbinZ q (a + b) (↑a + j) * qbinZ q (b + c + 1) (↑b + j) *
        qbinZ q (c + a) (↑c + j))
      = pw q j * z ^ j * qbinZ q (a + b) (↑a + j) * qbinZ q (b + c + 1) (↑b + j) *
        ((1 - q ^ (a + c + 1)) * qbinZ q (c + a) (↑c + j)) := by ring
  rw [this, key, ← e3]
  ring

/-- Pattern `(0,1,1)` reduces to Theorem B's sum evaluated at `z` and `z/q`. -/
theorem reduction_011 {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (z : K) (R a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z R a b c 0 1 1
      = dixonSum q z R a b c 1 1 1 - q ^ (a + 1) * dixonSum q (z / q) R a b c 1 1 1 := by
  unfold dixonSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have key := absorb_top hq (c + a) ((c : ℤ) + j)
  have e1 : q ^ (c + a + 1) = q ^ (a + c + 1) := by ring_nf
  have e2 : (z / q) ^ j = z ^ j * (q ^ j)⁻¹ := by rw [div_zpow, div_eq_mul_inv]
  have e3 : q ^ (a + 1) * (q ^ j)⁻¹ = q ^ (((c + a : ℕ) : ℤ) + 1 - ((c : ℤ) + j)) := by
    rw [← zpow_natCast, ← zpow_neg, ← zpow_add₀ hq0]; congr 1; push_cast; ring
  rw [e1] at key
  simp only [add_zero]
  rw [e2]
  have : (1 - q ^ (a + c + 1)) *
      (pw q j * z ^ j * qbinZ q (a + b + 1) (↑a + j) * qbinZ q (b + c + 1) (↑b + j) *
        qbinZ q (c + a) (↑c + j))
      = pw q j * z ^ j * qbinZ q (a + b + 1) (↑a + j) * qbinZ q (b + c + 1) (↑b + j) *
        ((1 - q ^ (a + c + 1)) * qbinZ q (c + a) (↑c + j)) := by ring
  rw [this, key, ← e3]
  ring

/-- Theorem C (i): closed form for pattern `(0,0,1)`, assuming Theorem A. -/
theorem thmC_i {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hA : ThmA q)
    {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 2) a b c 0 0 1
      = rhsA q z a b (c + 1) - q ^ (c + 1) * rhsA q (q * z) a b (c + 1) := by
  rw [reduction_001 hq hq0]
  have e : a + b + c + 2 = a + b + (c + 1) + 1 := by ring
  rw [e, hA z hz, hA (q * z) (mul_ne_zero hq0 hz)]

/-- Theorem C (ii): closed form for pattern `(0,1,1)`, assuming Theorem B. -/
theorem thmC_ii {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hB : ThmB q)
    {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 1) a b c 0 1 1
      = rhsB q z a b c - q ^ (a + 1) * rhsB q (z / q) a b c := by
  rw [reduction_011 hq hq0, hB z hz, hB (z / q) (div_ne_zero hz hq0)]

end QPent
