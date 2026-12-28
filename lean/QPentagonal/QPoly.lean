import QPentagonal.Basic

/-!
# Gaussian polynomials in `ℤ[X]`

`qbinPoly n k` is the Gaussian binomial `[n, k]` as an integer polynomial, defined by the
`q`-Pascal recurrence. Its value at `q` (not a root of unity) is `qbinZ q n k`, and its value at
`1` is `n.choose k`.
-/

open Polynomial Finset

namespace QPent

/-- The Gaussian polynomial `[n, k]`. -/
noncomputable def qbinPoly : ℕ → ℕ → ℤ[X]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => qbinPoly n k + X ^ (k + 1) * qbinPoly n (k + 1)

/-- Integer-index version. -/
noncomputable def qbinPolyZ (n : ℕ) (k : ℤ) : ℤ[X] := if 0 ≤ k then qbinPoly n k.toNat else 0

/-- `∏_{t<m} (1 - X^{e+t})`, i.e. `(q^e; q)_m`. -/
noncomputable def qPowPoch (e m : ℕ) : ℤ[X] := ∏ t ∈ range m, (1 - X ^ (e + t))

variable {K : Type*} [Field K]

/-- `q`-Pascal for `qbinZ`. -/
lemma qbinZ_pascal {q : K} (hq : NotRootOfUnity q) (n k : ℕ) :
    qbinZ q (n + 1) ((k + 1 : ℕ) : ℤ) = qbinZ q n (k : ℤ) + q ^ (k + 1) * qbinZ q n ((k + 1 : ℕ) : ℤ) := by
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, n = k + 1 + d := ⟨n - (k + 1), by omega⟩
    rw [qbinZ_of_nat (by omega), qbinZ_of_nat (by omega), qbinZ_of_nat (by omega),
      show k + 1 + d + 1 - (k + 1) = d + 1 by omega, show k + 1 + d - k = d + 1 by omega,
      show k + 1 + d - (k + 1) = d by omega, qfac_succ q (k + 1 + d), qfac_succ q d, qfac_succ q k]
    have h1 := qfac_ne_zero hq k; have h2 := qfac_ne_zero hq d
    have h3 : 1 - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have h4 : 1 - q ^ (d + 1) ≠ 0 := one_sub_pow_ne_zero hq (by omega)
    have h5 := qfac_ne_zero hq (k + 1 + d)
    field_simp
    ring
  · rcases Nat.lt_or_ge n k with h' | h'
    · rw [qbinZ_of_gt (by push_cast; omega), qbinZ_of_gt (n := n) (k := (k : ℤ)) (by omega),
        qbinZ_of_gt (n := n) (by push_cast; omega)]; ring
    · have : n = k := by omega
      subst this
      rw [qbinZ_of_nat le_rfl, qbinZ_of_nat le_rfl, qbinZ_of_gt (by push_cast; omega)]
      have h1 := qfac_ne_zero hq (n + 1); have h2 := qfac_ne_zero hq n
      simp only [Nat.sub_self, qfac_zero, mul_one, mul_zero, add_zero]
      rw [div_self h1, div_self h2]

lemma aeval_qbinPoly {q : K} (hq : NotRootOfUnity q) (n k : ℕ) :
    aeval q (qbinPoly n k) = qbinZ q n (k : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [qbinPoly, qbinZ]
    | succ k => rw [qbinPoly, qbinZ_of_gt (by push_cast; omega), map_zero]
  | succ n ih =>
    cases k with
    | zero =>
      rw [qbinPoly, map_one, qbinZ_of_nat (by omega), Nat.sub_zero, qfac_zero, one_mul,
        div_self (qfac_ne_zero hq _)]
    | succ k =>
      rw [qbinPoly, map_add, map_mul, ih, ih, qbinZ_pascal hq, map_pow, aeval_X]

lemma aeval_qbinPolyZ {q : K} (hq : NotRootOfUnity q) (n : ℕ) (k : ℤ) :
    aeval q (qbinPolyZ n k) = qbinZ q n k := by
  rw [qbinPolyZ]
  split_ifs with h
  · rw [aeval_qbinPoly hq, Int.toNat_of_nonneg h]
  · rw [map_zero, qbinZ_of_neg (by omega)]

lemma eval_one_qbinPoly (n k : ℕ) : (qbinPoly n k).eval 1 = (n.choose k : ℤ) := by
  induction n generalizing k with
  | zero => cases k <;> simp [qbinPoly]
  | succ n ih =>
    cases k with
    | zero => simp [qbinPoly]
    | succ k => rw [qbinPoly, eval_add, eval_mul, ih, ih, Nat.choose_succ_succ]; simp

lemma eval_one_qbinPolyZ (n : ℕ) (k : ℤ) :
    (qbinPolyZ n k).eval 1 = if 0 ≤ k then (n.choose k.toNat : ℤ) else 0 := by
  rw [qbinPolyZ]; split_ifs <;> simp [eval_one_qbinPoly]

lemma aeval_qPowPoch (q : K) (e m : ℕ) : aeval q (qPowPoch e m) = qPoch (q ^ e) q m := by
  induction m with
  | zero => simp [qPowPoch]
  | succ m ih =>
    rw [qPowPoch, prod_range_succ, ← qPowPoch, map_mul, ih, qPoch_succ]
    simp [pow_add]

end QPent
