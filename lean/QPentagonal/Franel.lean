import QPentagonal.Main
import QPentagonal.QPoly

/-!
# The Franel formula

`f_N = ∑_k binom(N,k)^3 = (1+ε) ∑_m 4^m (⌊3N/2⌋-m)! / ((2m+ε)! (⌊N/2⌋-m)!^3)`, `ε = N mod 2`.

Theorems A and B at `z = -1`, `a = b = c = n` are identities between integer polynomials in `q`
(all signs cancel). They hold at the infinitely many rational points `q = 2, 3, 4, …` (which are
not roots of unity), hence as polynomial identities, and we evaluate at `q = 1`.
-/

open Finset Polynomial

namespace QPent

variable {K : Type*} [Field K]

/-! ### Generalities -/

lemma neg_one_zpow_natAbs (j : ℤ) : (-1 : K) ^ j = (-1) ^ j.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simp
  · rw [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, inv_neg, inv_one]

lemma pent_exp_nonneg (j : ℤ) : 0 ≤ j * (3 * j - 1) / 2 := by
  apply Int.ediv_nonneg _ (by norm_num)
  rcases le_or_gt j 0 with h | h <;> nlinarith

lemma pw_neg_one (q : K) (j : ℤ) : pw q j * (-1 : K) ^ j = q ^ (j * (3 * j - 1) / 2).toNat := by
  rw [pw, neg_one_zpow_natAbs, show q ^ (j * (3 * j - 1) / 2).toNat = q ^ (j * (3 * j - 1) / 2) by
    rw [← zpow_natCast, Int.toNat_of_nonneg (pent_exp_nonneg j)]]
  have h : ((-1 : K) ^ j.natAbs) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (q ^ (j * (3 * j - 1) / 2)) * h

lemma aeval_int (x : ℤ) (P : ℤ[X]) : aeval (x : ℚ) P = ((P.eval x : ℤ) : ℚ) := by
  rw [← eq_intCast (algebraMap ℤ ℚ), aeval_algebraMap_apply]; simp

lemma notRoot_rat (i : ℕ) : NotRootOfUnity ((i : ℚ) + 2) := by
  intro n hn
  exact (one_lt_pow₀ (by have := (Nat.cast_nonneg i : (0 : ℚ) ≤ i); linarith : (1 : ℚ) < (i : ℚ) + 2)
    (by omega)).ne'

/-- Two integer polynomials agreeing at all rational points `q = i + 2` are equal. -/
lemma int_poly_eq (P Q : ℤ[X]) (h : ∀ i : ℕ, aeval ((i : ℚ) + 2) P = aeval ((i : ℚ) + 2) Q) :
    P = Q := by
  rw [← sub_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => (i : ℤ) + 2)
  · intro i j hij; simp only [add_left_inj, Nat.cast_inj] at hij; exact hij
  · intro i
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, sub_eq_zero]
    have := h i
    rw [show ((i : ℚ) + 2) = (((i : ℤ) + 2 : ℤ) : ℚ) by push_cast; ring, aeval_int, aeval_int] at this
    exact_mod_cast this

/-- Reindexing `j ↦ n + j`. -/
lemma sum_Icc_shift {M : Type*} [AddCommMonoid M] (g : ℕ → M) (n R : ℕ) (hR : n ≤ R) :
    ∑ j ∈ Icc (-(R : ℤ)) R, (if 0 ≤ (n : ℤ) + j then g ((n : ℤ) + j).toNat else 0)
      = ∑ k ∈ range (n + R + 1), g k := by
  rw [← Finset.sum_subset (s₁ := Icc (-(n : ℤ)) R) (Icc_subset_Icc (by omega) le_rfl)
    (fun j hj hj' => by simp only [Finset.mem_Icc] at hj hj'; rw [if_neg (by omega)])]
  apply Finset.sum_nbij' (fun j => ((n : ℤ) + j).toNat) (fun k => (k : ℤ) - n)
  · intro j hj; simp only [Finset.mem_Icc, Finset.coe_range, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_range] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc, Finset.coe_range, Set.mem_Iio, Finset.mem_coe,
      Finset.mem_range] at hk ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_coe] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_coe, Finset.mem_range] at hk ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc, Finset.mem_coe] at hj; rw [if_pos (by omega)]

lemma sum_choose_cube (N n R : ℕ) (hR : n ≤ R) (hN : N ≤ n + R) :
    ∑ j ∈ Icc (-(R : ℤ)) R, (if 0 ≤ (n : ℤ) + j then (N.choose ((n : ℤ) + j).toNat : ℤ) else 0) ^ 3
      = ∑ k ∈ range (N + 1), (N.choose k : ℤ) ^ 3 := by
  have e : ∀ j : ℤ, (if 0 ≤ (n : ℤ) + j then (N.choose ((n : ℤ) + j).toNat : ℤ) else 0) ^ 3
      = if 0 ≤ (n : ℤ) + j then (N.choose ((n : ℤ) + j).toNat : ℤ) ^ 3 else 0 := by
    intro j; split_ifs <;> simp
  simp only [e]
  rw [sum_Icc_shift (fun k => (N.choose k : ℤ) ^ 3) n R hR]
  symm
  apply Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
  intro k hk hk'
  simp only [Finset.mem_range] at hk hk'
  rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma multi3 {q : K} (hq : NotRootOfUnity q) (A B C D : ℕ) :
    qfac q (A + B + C + D) / (qfac q A * qfac q B * qfac q C * qfac q D)
      = qbinZ q (A + B + C + D) (A : ℤ) * qbinZ q (B + C + D) (B : ℤ) * qbinZ q (C + D) (C : ℤ) := by
  rw [qbinZ_of_nat (by omega), qbinZ_of_nat (by omega), qbinZ_of_nat (by omega),
    show A + B + C + D - A = B + C + D by omega, show B + C + D - B = C + D by omega,
    show C + D - C = D by omega]
  have := qfac_ne_zero hq
  have h1 := this A; have h2 := this B; have h3 := this C; have h4 := this D
  have h5 := this (B + C + D); have h6 := this (C + D)
  field_simp

lemma multi3_nat (A B C D : ℕ) :
    ((A + B + C + D).choose A * (B + C + D).choose B * (C + D).choose C : ℚ)
      = (A + B + C + D).factorial / (A.factorial * B.factorial * C.factorial * D.factorial) := by
  rw [Nat.cast_choose ℚ (by omega : A ≤ A + B + C + D), Nat.cast_choose ℚ (by omega : B ≤ B + C + D),
    Nat.cast_choose ℚ (by omega : C ≤ C + D),
    show A + B + C + D - A = B + C + D by omega, show B + C + D - B = C + D by omega,
    show C + D - C = D by omega]
  have h1 := Nat.factorial_ne_zero A; have h2 := Nat.factorial_ne_zero B
  have h3 := Nat.factorial_ne_zero C; have h4 := Nat.factorial_ne_zero D
  have h5 := Nat.factorial_ne_zero (B + C + D); have h6 := Nat.factorial_ne_zero (C + D)
  field_simp

/-! ### The polynomials -/

noncomputable def phiNegPoly (m : ℕ) : ℤ[X] := ∏ t ∈ range m, (1 + X ^ t) * (1 + X ^ (t + 1))

noncomputable def psiNegPoly (m : ℕ) : ℤ[X] := ∏ t ∈ range m, (1 + X ^ (t + 2)) * (1 + X ^ t)

lemma aeval_phiNeg (q : K) (m : ℕ) : aeval q (phiNegPoly m) = phi q (-1) m := by
  rw [phi]
  induction m with
  | zero => simp [phiNegPoly]
  | succ m ih =>
    rw [phiNegPoly, prod_range_succ, ← phiNegPoly, map_mul, ih, qPoch_succ, qPoch_succ]
    simp only [map_mul, map_add, map_one, map_pow, aeval_X]; ring

lemma aeval_psiNeg (q : K) (m : ℕ) :
    aeval q (psiNegPoly m) = qPoch (q ^ 2 * (-1)) q m * qPoch (1 / (-1)) q m := by
  induction m with
  | zero => simp [psiNegPoly]
  | succ m ih =>
    rw [psiNegPoly, prod_range_succ, ← psiNegPoly, map_mul, ih, qPoch_succ, qPoch_succ]
    simp only [map_mul, map_add, map_one, map_pow, aeval_X]; ring

lemma eval_one_phiNeg (m : ℕ) : (phiNegPoly m).eval 1 = 4 ^ m := by
  simp [phiNegPoly, eval_prod]

lemma eval_one_psiNeg (m : ℕ) : (psiNegPoly m).eval 1 = 4 ^ m := by
  simp [psiNegPoly, eval_prod]

/-- Even case, left side. -/
noncomputable def frLe (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Icc (-((n + n + n + 1 : ℕ) : ℤ)) (n + n + n + 1 : ℕ),
    X ^ (j * (3 * j - 1) / 2).toNat * qbinPolyZ (n + n) ((n : ℤ) + j) ^ 3

/-- Even case, right side. -/
noncomputable def frRe (n : ℕ) : ℤ[X] :=
  ∑ m ∈ range (n + 1), X ^ (m ^ 2) *
    (qbinPoly (2 * m + (n - m) + (n - m) + (n - m)) (2 * m) * qbinPoly ((n - m) + (n - m) + (n - m)) (n - m)
      * qbinPoly ((n - m) + (n - m)) (n - m)) * phiNegPoly m

/-- Odd case, left side. -/
noncomputable def frLo (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Icc (-((n + n + n + 1 : ℕ) : ℤ)) (n + n + n + 1 : ℕ),
    X ^ (j * (3 * j - 1) / 2).toNat * qbinPolyZ (n + n + 1) ((n : ℤ) + j) ^ 3

/-- Odd case, right side. -/
noncomputable def frRo (n : ℕ) : ℤ[X] :=
  (1 + X) * ∑ m ∈ range (n + 1), X ^ (m * (m + 1)) *
    (qbinPoly (2 * m + 1 + (n - m) + (n - m) + (n - m)) (2 * m + 1)
      * qbinPoly ((n - m) + (n - m) + (n - m)) (n - m) * qbinPoly ((n - m) + (n - m)) (n - m))
      * psiNegPoly m

lemma frLe_eq (n : ℕ) : frLe n = frRe n := by
  apply int_poly_eq
  intro i
  have hq := notRoot_rat i
  have hq0 : ((i : ℚ) + 2) ≠ 0 := by positivity
  have H := thmA hq hq0 (-1) (by norm_num) n n n
  rw [frLe, frRe, map_sum, map_sum]
  rw [dixonSum, rhsA, show min n (min n n) = n by simp] at H
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (H.trans (Finset.sum_congr rfl fun m hm => ?_))
  · simp only [map_mul, map_pow, aeval_X, aeval_qbinPolyZ hq, add_zero]
    linear_combination (-(qbinZ ((i : ℚ) + 2) (n + n) ((n : ℤ) + j)) ^ 3) * pw_neg_one ((i : ℚ) + 2) j
  · simp only [Finset.mem_range] at hm
    simp only [map_mul, map_pow, aeval_X, aeval_qbinPoly hq, aeval_phiNeg]
    rw [show n + n + n - m = 2 * m + (n - m) + (n - m) + (n - m) by omega, multi3 hq]

lemma frLo_eq (n : ℕ) : frLo n = frRo n := by
  apply int_poly_eq
  intro i
  have hq := notRoot_rat i
  have hq0 : ((i : ℚ) + 2) ≠ 0 := by positivity
  have H := thmB hq hq0 (-1) (by norm_num) n n n
  rw [frLo, frRo, map_mul, map_sum, map_sum,
    show aeval ((i : ℚ) + 2) (1 + X : ℤ[X]) = 1 - ((i : ℚ) + 2) * (-1) by simp; ring]
  rw [dixonSum, rhsB, show min n (min n n) = n by simp] at H
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (H.trans (congrArg _ (Finset.sum_congr rfl fun m hm => ?_)))
  · simp only [map_mul, map_pow, aeval_X, aeval_qbinPolyZ hq]
    linear_combination (-(qbinZ ((i : ℚ) + 2) (n + n + 1) ((n : ℤ) + j)) ^ 3) * pw_neg_one ((i : ℚ) + 2) j
  · simp only [Finset.mem_range] at hm
    simp only [map_mul, map_pow, aeval_X, aeval_qbinPoly hq, aeval_psiNeg]
    rw [show n + n + n + 1 - m = 2 * m + 1 + (n - m) + (n - m) + (n - m) by omega, multi3 hq]

/-- Franel, even `N = 2n`. -/
theorem franel_even (n : ℕ) :
    (∑ k ∈ range (2 * n + 1), ((2 * n).choose k : ℚ) ^ 3)
      = ∑ m ∈ range (n + 1), 4 ^ m * ((3 * n - m).factorial : ℚ)
          / ((2 * m).factorial * ((n - m).factorial : ℚ) ^ 3) := by
  have H := congrArg (eval 1) (frLe_eq n)
  simp only [frLe, frRe, eval_finset_sum, eval_mul, eval_pow, eval_X, one_pow, one_mul,
    eval_one_qbinPolyZ, eval_one_qbinPoly, eval_one_phiNeg] at H
  rw [sum_choose_cube (n + n) n (n + n + n + 1) (by omega) (by omega)] at H
  have H' := congrArg (fun x : ℤ => (x : ℚ)) H
  push_cast at H'
  rw [show 2 * n = n + n by ring, H']
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_range] at hm
  rw [multi3_nat, show 2 * m + (n - m) + (n - m) + (n - m) = 3 * n - m by omega]
  ring

/-- Franel, odd `N = 2n + 1`. -/
theorem franel_odd (n : ℕ) :
    (∑ k ∈ range (2 * n + 1 + 1), ((2 * n + 1).choose k : ℚ) ^ 3)
      = 2 * ∑ m ∈ range (n + 1), 4 ^ m * ((3 * n + 1 - m).factorial : ℚ)
          / ((2 * m + 1).factorial * ((n - m).factorial : ℚ) ^ 3) := by
  have H := congrArg (eval 1) (frLo_eq n)
  simp only [frLo, frRo, eval_finset_sum, eval_mul, eval_add, eval_pow, eval_X, eval_one, one_pow,
    one_mul, eval_one_qbinPolyZ, eval_one_qbinPoly, eval_one_psiNeg] at H
  rw [sum_choose_cube (n + n + 1) n (n + n + n + 1) (by omega) (by omega)] at H
  have H' := congrArg (fun x : ℤ => (x : ℚ)) H
  push_cast at H'
  rw [show 2 * n + 1 = n + n + 1 by ring, H', Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_range] at hm
  rw [multi3_nat, show 2 * m + 1 + (n - m) + (n - m) + (n - m) = 3 * n + 1 - m by omega]
  ring

/-- **The Franel formula** (Corollary `franel` of the paper):
`∑_k binom(N,k)^3 = (1+ε) ∑_{m ≤ ⌊N/2⌋} 4^m (⌊3N/2⌋-m)! / ((2m+ε)! (⌊N/2⌋-m)!^3)`,
`ε = N mod 2`. -/
theorem franel (N : ℕ) :
    (∑ k ∈ range (N + 1), (N.choose k : ℚ) ^ 3)
      = (1 + (N % 2 : ℕ)) * ∑ m ∈ range (N / 2 + 1), 4 ^ m * ((3 * N / 2 - m).factorial : ℚ)
          / ((2 * m + N % 2).factorial * ((N / 2 - m).factorial : ℚ) ^ 3) := by
  obtain ⟨n, rfl | rfl⟩ := Nat.even_or_odd' N
  · rw [franel_even, show 2 * n % 2 = 0 by omega, show 2 * n / 2 = n by omega,
      show 3 * (2 * n) / 2 = 3 * n by omega]
    simp
  · rw [franel_odd, show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 1) / 2 = n by omega,
      show 3 * (2 * n + 1) / 2 = 3 * n + 1 by omega]
    norm_num

end QPent
