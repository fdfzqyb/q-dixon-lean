import QPentagonal.Dixon
import QPentagonal.Connection

/-!
# Auxiliary lemmas for the proof of Theorem A

* `rq t = 1/(q;q)_t` for `t ≥ 0` and `0` for `t < 0`; the Dixon product is a constant
  times a product of six `rq`'s, which makes its symmetry and its ratios transparent.
* recurrences of the pentagonal weight `pw`.
* `qPoch` of a power of `q` in terms of `qfac`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- `1/(q;q)_t`, extended by `0` to negative `t`. -/
noncomputable def rq (q : K) (t : ℤ) : K := if 0 ≤ t then (qfac q t.toNat)⁻¹ else 0

lemma rq_nat (q : K) (t : ℕ) : rq q t = (qfac q t)⁻¹ := by simp [rq]

lemma rq_neg {q : K} {t : ℤ} (h : t < 0) : rq q t = 0 := by simp [rq]; omega

/-- `[A+B, A+j] = (q;q)_{A+B} · rq(A+j) · rq(B-j)`. -/
lemma qbinZ_eq_rq {q : K} (A B : ℕ) (j : ℤ) :
    qbinZ q (A + B) ((A : ℤ) + j) = qfac q (A + B) * rq q ((A : ℤ) + j) * rq q ((B : ℤ) - j) := by
  by_cases h1 : 0 ≤ (A : ℤ) + j
  · by_cases h2 : 0 ≤ (B : ℤ) - j
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, (A : ℤ) + j = k := ⟨((A : ℤ) + j).toNat, by omega⟩
      have hkn : k ≤ A + B := by omega
      have e : (B : ℤ) - j = ((A + B - k : ℕ) : ℤ) := by omega
      rw [hk, e, qbinZ_of_nat hkn, rq_nat, rq_nat]; field_simp
    · rw [rq_neg (t := (B : ℤ) - j) (by omega), qbinZ_of_gt (n := A + B) (k := (A : ℤ) + j) (by push_cast; omega)]; ring
  · rw [rq_neg (by omega), qbinZ_of_neg (by omega)]; ring

/-- The Dixon product `F(j) = [a+b,a+j][b+c,b+j][c+a,c+j]`. -/
noncomputable def Fd (q : K) (a b c : ℕ) (j : ℤ) : K :=
  qbinZ q (a + b) ((a : ℤ) + j) * qbinZ q (b + c) ((b : ℤ) + j) * qbinZ q (c + a) ((c : ℤ) + j)

lemma Fd_eq (q : K) (a b c : ℕ) (j : ℤ) :
    Fd q a b c j = qfac q (a + b) * qfac q (b + c) * qfac q (c + a) *
      (rq q (a + j) * rq q (a - j) * (rq q (b + j) * rq q (b - j)) * (rq q (c + j) * rq q (c - j))) := by
  rw [Fd, qbinZ_eq_rq, qbinZ_eq_rq, qbinZ_eq_rq]; ring

lemma Fd_neg (q : K) (a b c : ℕ) (j : ℤ) : Fd q a b c (-j) = Fd q a b c j := by
  rw [Fd_eq, Fd_eq]; simp only [sub_neg_eq_add, ← sub_eq_add_neg]; ring

/-- `rq(t+1) (1 - q^{t+1}) = rq t` for natural `t`. -/
lemma rq_succ {q : K} (hq : NotRootOfUnity q) (t : ℕ) :
    rq q ((t : ℤ) + 1) * (1 - q ^ (t + 1)) = rq q t := by
  rw [show (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) by push_cast; ring, rq_nat, rq_nat, qfac_succ]
  have := qfac_ne_zero hq t
  have := one_sub_pow_ne_zero hq (n := t + 1) (by omega)
  field_simp

/-- `rq(t-1) = rq(t) (1 - q^t)` for every integer `t`. -/
lemma rq_pred {q : K} (hq : NotRootOfUnity q) (t : ℤ) :
    rq q (t - 1) = rq q t * (1 - q ^ t) := by
  rcases lt_trichotomy t 0 with h | h | h
  · rw [rq_neg (by omega), rq_neg h]; ring
  · subst h; rw [rq_neg (by omega)]; simp
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = (s : ℤ) + 1 := ⟨(t - 1).toNat, by omega⟩
    rw [show (s : ℤ) + 1 - 1 = s by ring, ← rq_succ hq s,
      show ((s : ℤ) + 1) = ((s + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]

/-! ### The pentagonal weight -/

lemma pw_zero (q : K) : pw q 0 = 1 := by simp [pw]

lemma pw_succ (q : K) (hq0 : q ≠ 0) (n : ℕ) :
    pw q ((n : ℤ) + 1) = -(q ^ (3 * n + 1)) * pw q n := by
  unfold pw
  have e : ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - 1) / 2 = (n : ℤ) * (3 * n - 1) / 2 + (3 * n + 1) := by
    rw [show ((n : ℤ) + 1) * (3 * ((n : ℤ) + 1) - 1) = (n : ℤ) * (3 * n - 1) + (3 * n + 1) * 2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [e, zpow_add₀ hq0, show ((3 : ℤ) * n + 1) = ((3 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    show ((n : ℤ) + 1).natAbs = n + 1 by omega, show ((n : ℤ)).natAbs = n by omega]
  ring

lemma pw_neg_nat (q : K) (hq0 : q ≠ 0) (n : ℕ) : pw q (-(n : ℤ)) = q ^ n * pw q n := by
  unfold pw
  have e : (-(n : ℤ)) * (3 * (-(n : ℤ)) - 1) / 2 = (n : ℤ) * (3 * n - 1) / 2 + n := by
    rw [show (-(n : ℤ)) * (3 * (-(n : ℤ)) - 1) = (n : ℤ) * (3 * n - 1) + n * 2 by ring,
      Int.add_mul_ediv_right _ _ (by norm_num)]
  rw [e, zpow_add₀ hq0, zpow_natCast, Int.natAbs_neg]
  ring

/-- `pw(m) · C_m · (q;q)_{2m} = q^{2m^2}`. -/
lemma pw_Cm {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m : ℕ) :
    pw q m * (Cm q m * qfac q (2 * m)) = q ^ (2 * m * m) := by
  induction m with
  | zero => simp [pw_zero, Cm]
  | succ m ih =>
    have h1 := one_sub_pow_ne_zero hq (n := 2 * m + 1) (by omega)
    have h2 := one_sub_pow_ne_zero hq (n := 2 * m + 2) (by omega)
    calc pw q ((m + 1 : ℕ) : ℤ) * (Cm q (m + 1) * qfac q (2 * (m + 1)))
        = (q ^ (3 * m + 1) * q ^ (m + 1)) * (pw q m * (Cm q m * qfac q (2 * m))) := by
          rw [show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring, pw_succ q hq0,
            show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qfac_succ, qfac_succ]
          simp only [Cm]
          rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring]
          field_simp
      _ = q ^ (2 * (m + 1) * (m + 1)) := by rw [ih]; ring

/-! ### q-Pochhammer of powers of q -/

/-- `(q^{s+1}; q)_n = (q;q)_{s+n} / (q;q)_s`. -/
lemma qPoch_pow {q : K} (hq : NotRootOfUnity q) (s n : ℕ) :
    qPoch (q ^ (s + 1)) q n = qfac q (s + n) / qfac q s := by
  induction n with
  | zero => have := qfac_ne_zero hq s; simp [this]
  | succ n ih =>
    rw [qPoch_succ, ih, show s + (n + 1) = s + n + 1 by ring, qfac_succ]
    have := qfac_ne_zero hq s
    field_simp; ring

/-- The well-poised factor `W(α,i) = (α;q)_i (1-α q^{2i}) / ((1-α)(q;q)_i)`, written so as to
make sense at `α = 1`. -/
noncomputable def Wf (q α : K) (i : ℕ) : K :=
  if i = 0 then 1 else qPoch (α * q) q (i - 1) * (1 - α * q ^ (2 * i)) / qfac q i

end QPent
