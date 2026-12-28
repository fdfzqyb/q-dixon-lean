import QPentagonal.Corollary
import QPentagonal.QPoly

/-!
# The shift formula (`eq:shift`) and divisibility by `[n, k]`

Specialising Corollary `pent` at `z = q^{-r}` (and `z = q^{r+1}`, which gives the same `φ_m`),
`φ_m(q^{-r}) = (-1)^m q^{binom(m,2) - rm} (q)_{r+m}/(q)_{r-m}` turns the right-hand side into
`[n,k]` times a Laurent polynomial in `q` with integer coefficients.
-/

open Finset Polynomial

namespace QPent

universe u

variable {K : Type*} [Field K]

lemma qPoch_eq_zero_of {x q : K} {t m : ℕ} (ht : t < m) (h : x * q ^ t = 1) : qPoch x q m = 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [qPoch_succ]
    rcases Nat.lt_or_ge t m with h' | h'
    · rw [ih h', zero_mul]
    · rw [show t = m by omega] at h; rw [h, sub_self, mul_zero]

lemma qPoch_neg_pow {q : K} (hq0 : q ≠ 0) (r m : ℕ) (hm : m ≤ r) :
    qPoch (q ^ (-(r : ℤ))) q m * qfac q (r - m) * q ^ (r * m)
      = (-1) ^ m * q ^ (m.choose 2) * qfac q r := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨d, rfl⟩ : ∃ d, r = m + 1 + d := ⟨r - (m + 1), by omega⟩
    have ih' := ih (by omega)
    rw [show m + 1 + d - m = d + 1 by omega, qfac_succ, zpow_neg, zpow_natCast] at ih'
    rw [show m + 1 + d - (m + 1) = d by omega, qPoch_succ, zpow_neg, zpow_natCast,
      show (m + 1).choose 2 = m.choose 2 + m by simp [Nat.choose_succ_succ, add_comm]]
    have hE : q ^ (m + 1 + d) ≠ 0 := pow_ne_zero _ hq0
    have key : (1 - (q ^ (m + 1 + d))⁻¹ * q ^ m) * q ^ ((m + 1 + d) * (m + 1))
        = -q ^ m * (1 - q ^ (d + 1)) * q ^ ((m + 1 + d) * m) := by
      rw [show (m + 1 + d) * (m + 1) = (m + 1 + d) * m + (m + 1 + d) by ring, pow_add]
      field_simp
      ring
    linear_combination (qPoch (q ^ (m + 1 + d))⁻¹ q m * qfac q d) * key + (-q ^ m) * ih'

/-- `φ_m(q^{-r})` for `m ≤ r`. -/
lemma phi_neg_pow {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (r m : ℕ) (hm : m ≤ r) :
    phi q (q ^ (-(r : ℤ))) m
      = (-1) ^ m * q ^ (m.choose 2) * qfac q (r + m) / (qfac q (r - m) * q ^ (r * m)) := by
  have h := qPoch_neg_pow hq0 r m hm
  have e : q / q ^ (-(r : ℤ)) = q ^ (r + 1) := by
    rw [zpow_neg, zpow_natCast, div_inv_eq_mul, pow_succ, mul_comm]
  rw [phi, e, qPoch_pow hq]
  have h1 := qfac_ne_zero hq (r - m); have h2 := qfac_ne_zero hq r
  have h3 : q ^ (r * m) ≠ 0 := pow_ne_zero _ hq0
  rw [eq_div_iff (mul_ne_zero h1 h3)]
  field_simp
  linear_combination (qfac q (r + m)) * h

lemma phi_neg_pow_zero {q : K} (hq0 : q ≠ 0) (r m : ℕ) (hm : r < m) :
    phi q (q ^ (-(r : ℤ))) m = 0 := by
  rw [phi, qPoch_eq_zero_of hm, zero_mul]
  rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hq0)]

lemma phi_swap {q : K} (hq0 : q ≠ 0) (r m : ℕ) :
    phi q (q ^ ((r : ℤ) + 1)) m = phi q (q ^ (-(r : ℤ))) m := by
  have e1 : q / q ^ ((r : ℤ) + 1) = q ^ (-(r : ℤ)) := by
    rw [zpow_add₀ hq0, zpow_one, zpow_neg, zpow_natCast]; field_simp
  have e2 : q / q ^ (-(r : ℤ)) = q ^ ((r : ℤ) + 1) := by
    rw [zpow_add₀ hq0, zpow_one, zpow_neg, zpow_natCast, div_inv_eq_mul, mul_comm]
  rw [phi, phi, e1, e2, mul_comm]

lemma exp_pent (m : ℕ) : (3 * m ^ 2 - m) / 2 = m ^ 2 + m.choose 2 := by
  rw [Nat.choose_two_right]
  have h1 : m ≤ m ^ 2 := by rw [sq]; exact Nat.le_mul_self m
  have h2 : m * (m - 1) = m ^ 2 - m := by rw [Nat.mul_sub_one, sq]
  rw [h2]
  generalize m ^ 2 = M at *
  omega

/-- **The shift formula** (`eq:shift` of the paper): for `s = -r` or `s = r + 1`,
`∑_j (-1)^j q^{j(3j-1)/2 + sj} [n,k-j][n,k+j]
   = [n,k] ∑_{m ≤ r} (-1)^m q^{(3m²-m)/2 - rm} [r+m, 2m] (q^{k-m+1})_m (q^{n-k-m+1})_m`. -/
theorem pent_shift {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (n k r : ℕ) (hk : k ≤ n) (s : ℤ)
    (hs : s = -(r : ℤ) ∨ s = r + 1) :
    ∑ j ∈ Icc (-(n : ℤ)) n, pw q j * q ^ (s * j) * qbinZ q n ((k : ℤ) - j) * qbinZ q n ((k : ℤ) + j)
      = qbinZ q n k * ∑ m ∈ range (min (min k (n - k)) r + 1),
          (-1) ^ m * q ^ ((3 * m ^ 2 - m) / 2) / q ^ (r * m) * qbinZ q (r + m) ((2 * m : ℕ) : ℤ)
            * qPoch (q ^ (k - m + 1)) q m * qPoch (q ^ (n - k - m + 1)) q m := by
  have hz : q ^ s ≠ 0 := zpow_ne_zero _ hq0
  have H := cor_pent' hq hq0 hz n k hk
  simp only [← zpow_mul] at H
  rw [H]
  congr 1
  have hphi : ∀ m, phi q (q ^ s) m = phi q (q ^ (-(r : ℤ))) m := by
    intro m; rcases hs with rfl | rfl
    · rfl
    · exact phi_swap hq0 r m
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range] at hm
    rw [hphi, phi_neg_pow_zero hq0 r m (by omega), mul_zero]
  · intro m hm
    simp only [Finset.mem_range] at hm
    rw [hphi, phi_neg_pow hq hq0 r m (by omega), exp_pent, pow_add,
      qPoch_pow hq, qPoch_pow hq, show k - m + m = k by omega, show n - k - m + m = n - k by omega,
      qbinZ_of_nat (by omega), qbinZ_of_nat (by omega), qbinZ_of_nat (by omega),
      qbinZ_of_nat (by omega), show r + m - 2 * m = r - m by omega, show 2 * m - m = m by omega]
    have := qfac_ne_zero hq
    have h1 := qfac_ne_zero hq k; have h2 := qfac_ne_zero hq (n - k); have h3 := qfac_ne_zero hq m
    have h4 := qfac_ne_zero hq (2 * m); have h5 := qfac_ne_zero hq (k - m)
    have h6 := qfac_ne_zero hq (n - k - m); have h7 := qfac_ne_zero hq (r - m)
    have h8 := qfac_ne_zero hq (r + m); have h9 : q ^ (r * m) ≠ 0 := pow_ne_zero _ hq0
    field_simp

/-- The integer polynomial `q^{r²} ∑_m (-1)^m q^{(3m²-m)/2 - rm} [r+m,2m] (q^{k-m+1})_m (q^{n-k-m+1})_m`. -/
noncomputable def shiftPoly (n k r : ℕ) : ℤ[X] :=
  ∑ m ∈ range (min (min k (n - k)) r + 1),
    Polynomial.C ((-1) ^ m) * X ^ ((3 * m ^ 2 - m) / 2 + r * (r - m)) * qbinPoly (r + m) (2 * m)
      * qPowPoch (k - m + 1) m * qPowPoch (n - k - m + 1) m

/-- **Divisibility.** For every `s ∈ ℤ` there is a single integer polynomial `P` (depending only
on `n, k, s`) and an exponent `e` such that, in every field and for every `q` that is not a root of
unity, `q^e · ∑_j (-1)^j q^{j(3j-1)/2 + sj} [n,k-j][n,k+j] = [n,k] · P(q)`.
In other words `[n,k]` divides the left-hand side in `ℤ[q, q⁻¹]`. -/
theorem pent_dvd (n k : ℕ) (hk : k ≤ n) (s : ℤ) :
    ∃ (P : ℤ[X]) (e : ℕ), ∀ (K : Type u) [Field K] (q : K), NotRootOfUnity q → q ≠ 0 →
      q ^ e * ∑ j ∈ Icc (-(n : ℤ)) n,
          pw q j * q ^ (s * j) * qbinZ q n ((k : ℤ) - j) * qbinZ q n ((k : ℤ) + j)
        = qbinZ q n k * aeval q P := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, s = -(r : ℤ) ∨ s = r + 1 := by
    rcases le_or_gt s 0 with h | h
    · exact ⟨(-s).toNat, Or.inl (by omega)⟩
    · exact ⟨(s - 1).toNat, Or.inr (by omega)⟩
  refine ⟨shiftPoly n k r, r ^ 2, ?_⟩
  intro K _ q hq hq0
  rw [pent_shift hq hq0 n k r hk s hr, shiftPoly, map_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_range] at hm
  simp only [map_mul, map_pow, aeval_X, aeval_qbinPoly hq, aeval_qPowPoch, map_neg,
    map_one, algebraMap_int_eq, eq_intCast, Int.cast_pow, Int.cast_neg, Int.cast_one]
  obtain ⟨d, rfl⟩ : ∃ d, r = m + d := ⟨r - m, by omega⟩
  rw [show m + d - m = d by omega, pow_add, show (m + d) ^ 2 = (m + d) * m + (m + d) * d by ring,
    pow_add]
  have h9 : q ^ ((m + d) * m) ≠ 0 := pow_ne_zero _ hq0
  field_simp
  simp only [pow_add]
  ring

end QPent
