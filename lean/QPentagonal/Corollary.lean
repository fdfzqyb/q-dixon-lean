import QPentagonal.Main

/-!
# The limit `c → ∞` of Theorem A (Corollary `pent` of the paper)

The limit is taken algebraically. For fixed `a b`, both sides of Theorem A are polynomials in
`x = q^c` (for `c ≥ a + b`); they agree at the infinitely many points `x = q^c`, hence as
polynomials, and evaluating at `x = 0` gives the corollary.
-/

open Finset Polynomial

namespace QPent

variable {K : Type*} [Field K]

/-- `(x u; q)_n` as a polynomial in `x`. -/
noncomputable def qPochX (q u : K) (n : ℕ) : K[X] := ∏ t ∈ range n, (1 - C (u * q ^ t) * X)

lemma eval_qPochX (q u x : K) (n : ℕ) : (qPochX q u n).eval x = qPoch (x * u) q n := by
  induction n with
  | zero => simp [qPochX]
  | succ n ih =>
    rw [qPochX, Finset.prod_range_succ, ← qPochX, eval_mul, ih, qPoch_succ]
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]; ring

lemma qPoch_zero_left (q : K) (n : ℕ) : qPoch 0 q n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [qPoch_succ, ih]; ring

/-- `q^i` is injective in `i` when `q` is not a root of unity. -/
lemma pow_injective {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) : Function.Injective (fun i : ℕ => q ^ i) := by
  intro i j hij
  simp only at hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · apply hq (j - i) (by omega)
    have : q ^ i * q ^ (j - i) = q ^ i * 1 := by rw [← pow_add, show i + (j - i) = j by omega, hij, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ hq0) this
  · apply hq (i - j) (by omega)
    have : q ^ j * q ^ (i - j) = q ^ j * 1 := by rw [← pow_add, show j + (i - j) = i by omega, ← hij, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero _ hq0) this

/-- Two polynomials that agree at `q^c` for all `c ≥ c₀` are equal. -/
lemma poly_eq_of_pow {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (P Q : K[X]) (c₀ : ℕ)
    (h : ∀ c, c₀ ≤ c → P.eval (q ^ c) = Q.eval (q ^ c)) : P = Q := by
  rw [← sub_eq_zero]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.infinite_of_injective_forall_mem (f := fun i : ℕ => q ^ (i + c₀))
  · intro i j hij
    have := pow_injective hq hq0 hij
    omega
  · intro i
    simp only [Set.mem_setOf_eq, IsRoot, eval_sub, sub_eq_zero]
    exact h _ (by omega)

/-- `qfac B · rq (c - j) = (q^{c+1-j}; q)_t` when `B = c - j + t`. -/
lemma fac_rq {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (c : ℕ) (j : ℤ) (t B : ℕ)
    (hd : 0 ≤ (c : ℤ) - j) (hB : (B : ℤ) = (c : ℤ) - j + t) :
    qfac q B * rq q ((c : ℤ) - j) = qPoch (q ^ c * q ^ (1 - j)) q t := by
  obtain ⟨d, hd'⟩ : ∃ d : ℕ, (c : ℤ) - j = d := ⟨_, (Int.toNat_of_nonneg hd).symm⟩
  have e1 : q ^ c * q ^ (1 - j) = q ^ (d + 1) := by
    rw [← zpow_natCast q c, ← zpow_add₀ hq0, ← zpow_natCast]; congr 1; push_cast; omega
  have hB' : B = d + t := by omega
  rw [hd', rq_nat, e1, qPoch_pow hq, hB', div_eq_mul_inv]

/-! ### The two sides as polynomials in `x = q^c` -/

/-- The `c`-free part of the `j`-th term. -/
noncomputable def corCoef (q z : K) (a b : ℕ) (j : ℤ) : K :=
  pw q j * z ^ j * qbinZ q (a + b) ((a : ℤ) + j) * rq q ((b : ℤ) + j) * rq q ((a : ℤ) - j)

noncomputable def corP (q z : K) (a b : ℕ) : K[X] :=
  ∑ j ∈ Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ),
    C (corCoef q z a b j) * qPochX q (q ^ (1 - j)) ((b : ℤ) + j).toNat *
      qPochX q (q ^ (1 + j)) ((a : ℤ) - j).toNat

noncomputable def corR (q z : K) (a b m : ℕ) : K :=
  q ^ (m ^ 2) * phi q z m / (qfac q (2 * m) * qfac q (a - m) * qfac q (b - m))

noncomputable def corQ (q z : K) (a b : ℕ) : K[X] :=
  ∑ m ∈ range (min a b + 1), C (corR q z a b m) * qPochX q (q ^ (1 - (m : ℤ))) (a + b)

lemma corP_eval {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (z : K) (a b c : ℕ) (hc : a + b ≤ c) :
    (corP q z a b).eval (q ^ c) = dixonSum q z (a + b + c + 1) a b c 0 0 0 := by
  rw [corP, eval_finset_sum, dixonSum]
  apply Finset.sum_subset_zero_on_sdiff
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; push_cast at hj ⊢; omega
  · intro j hj
    simp only [Finset.mem_sdiff, Finset.mem_Icc] at hj
    push_cast at hj
    rcases lt_or_ge j (-(a : ℤ)) with h | h
    · rw [qbinZ_of_neg (by omega)]; ring
    · rw [qbinZ_of_gt (n := a + b + 0) (by push_cast; omega)]; ring
  · intro j hj
    simp only [eval_mul, eval_C, eval_qPochX, add_zero]
    rw [qbinZ_eq_rq b c j, qbinZ_eq_rq c a j]
    by_cases h : -(b : ℤ) ≤ j ∧ j ≤ a
    · have h1 := fac_rq hq hq0 c j ((b : ℤ) + j).toNat (b + c) (by omega) (by push_cast; omega)
      have h2 := fac_rq hq hq0 c (-j) ((a : ℤ) - j).toNat (c + a) (by omega) (by push_cast; omega)
      simp only [sub_neg_eq_add] at h2
      rw [← h1, ← h2, corCoef]; ring
    · rcases not_and_or.mp h with h | h
      · rw [corCoef, rq_neg (t := (b : ℤ) + j) (by omega)]; ring
      · rw [corCoef, rq_neg (t := (a : ℤ) - j) (by omega)]; ring

lemma corQ_eval {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (z : K) (a b c : ℕ) (hc : a + b ≤ c) :
    (corQ q z a b).eval (q ^ c) = rhsA q z a b c := by
  rw [corQ, eval_finset_sum, rhsA, show min a (min b c) = min a b by omega]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Finset.mem_range] at hm
  simp only [eval_mul, eval_C, eval_qPochX]
  have h1 := fac_rq hq hq0 c m (a + b) (a + b + c - m) (by omega) (by push_cast; omega)
  rw [show (c : ℤ) - m = ((c - m : ℕ) : ℤ) by omega, rq_nat] at h1
  rw [← h1, corR]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- The `c`-free identity behind the corollary. -/
lemma cor_aux {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) (a b : ℕ) :
    ∑ j ∈ Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ), corCoef q z a b j
      = ∑ m ∈ range (min a b + 1), corR q z a b m := by
  have hPQ : corP q z a b = corQ q z a b :=
    poly_eq_of_pow hq hq0 _ _ (a + b) (fun c hc => by
      rw [corP_eval hq hq0 z a b c hc, corQ_eval hq hq0 z a b c hc, thmA hq hq0 z hz a b c])
  have := congrArg (eval 0) hPQ
  simpa [corP, corQ, eval_finset_sum, eval_qPochX, qPoch_zero_left] using this

/-- **Corollary (limit `c → ∞` of Theorem A)**, factorial form. -/
theorem cor_pent {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) (a b : ℕ) :
    ∑ j ∈ Icc (-((a + b : ℕ) : ℤ)) (a + b : ℕ),
        pw q j * z ^ j * qbinZ q (a + b) ((a : ℤ) + j) * qbinZ q (a + b) ((b : ℤ) + j)
      = qfac q (a + b) * ∑ m ∈ range (min a b + 1),
          q ^ (m ^ 2) * phi q z m / (qfac q (2 * m) * qfac q (a - m) * qfac q (b - m)) := by
  show _ = qfac q (a + b) * ∑ m ∈ range (min a b + 1), corR q z a b m
  rw [← cor_aux hq hq0 hz, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := qbinZ_eq_rq (q := q) b a j
  rw [add_comm b a] at h
  rw [h, corCoef]; ring

/-- Symmetry of the integer-index `q`-binomial. -/
lemma qbinZ_symm (q : K) (n : ℕ) (i : ℤ) : qbinZ q n ((n : ℤ) - i) = qbinZ q n i := by
  by_cases h : 0 ≤ i ∧ i ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k := ⟨i.toNat, by omega⟩
    have hk : k ≤ n := by omega
    rw [show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by omega, qbinZ_of_nat (by omega), qbinZ_of_nat hk,
      Nat.sub_sub_self hk, mul_comm (qfac q (n - k))]
  · rcases not_and_or.mp h with h | h
    · rw [qbinZ_of_neg (k := i) (by omega), qbinZ_of_gt (k := (n : ℤ) - i) (by omega)]
    · rw [qbinZ_of_gt (k := i) (by omega), qbinZ_of_neg (k := (n : ℤ) - i) (by omega)]

/-- **Corollary `pent`** in the form of the paper:
`∑_j (-1)^j q^{j(3j-1)/2} z^j [n,k-j][n,k+j] = [n,k] ∑_m q^{m²} [k,m][n-k,m]/[2m,m] φ_m(z)`. -/
theorem cor_pent' {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) (n k : ℕ)
    (hk : k ≤ n) :
    ∑ j ∈ Icc (-(n : ℤ)) n, pw q j * z ^ j * qbinZ q n ((k : ℤ) - j) * qbinZ q n ((k : ℤ) + j)
      = qbinZ q n k * ∑ m ∈ range (min k (n - k) + 1),
          q ^ (m ^ 2) * (qbinZ q k m * qbinZ q (n - k) m / qbinZ q (2 * m) m) * phi q z m := by
  obtain ⟨b, rfl⟩ : ∃ b, n = k + b := ⟨n - k, by omega⟩
  have H := cor_pent hq hq0 hz k b
  rw [show k + b - k = b by omega]
  calc _ = ∑ j ∈ Icc (-((k + b : ℕ) : ℤ)) (k + b : ℕ),
        pw q j * z ^ j * qbinZ q (k + b) ((k : ℤ) + j) * qbinZ q (k + b) ((b : ℤ) + j) := by
        apply Finset.sum_congr rfl
        intro j _
        have e := qbinZ_symm q (k + b) ((b : ℤ) + j)
        rw [show ((k + b : ℕ) : ℤ) - ((b : ℤ) + j) = (k : ℤ) - j by push_cast; ring] at e
        rw [e]; ring
    _ = _ := H
    _ = _ := by
        rw [qbinZ_of_nat (by omega), show k + b - k = b by omega, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        simp only [Finset.mem_range] at hm
        rw [qbinZ_of_nat (by omega), qbinZ_of_nat (by omega), qbinZ_of_nat (by omega),
          show 2 * m - m = m by omega]
        have h1 := qfac_ne_zero hq k; have h2 := qfac_ne_zero hq b; have h3 := qfac_ne_zero hq m
        have h4 := qfac_ne_zero hq (k + b); have h5 := qfac_ne_zero hq (2 * m)
        have h6 := qfac_ne_zero hq (k - m); have h7 := qfac_ne_zero hq (b - m)
        field_simp

end QPent
