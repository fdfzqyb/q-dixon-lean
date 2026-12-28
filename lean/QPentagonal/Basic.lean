import Mathlib

/-!
# Basic q-series objects

We work over an arbitrary field `K` with a parameter `q : K` that is not a root of unity.
* `qPoch x q n = (x; q)_n = ∏_{i<n} (1 - x q^i)`
* `qfac q n = (q; q)_n`
* `qbinZ q n k` : the Gaussian binomial `[n, k]` for `n : ℕ` and an integer `k`,
  equal to `0` unless `0 ≤ k ≤ n`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- The q-Pochhammer symbol `(x; q)_n`. -/
def qPoch (x q : K) : ℕ → K
  | 0 => 1
  | n + 1 => qPoch x q n * (1 - x * q ^ n)

/-- `(q; q)_n`. -/
def qfac (q : K) (n : ℕ) : K := qPoch q q n

@[simp] lemma qPoch_zero (x q : K) : qPoch x q 0 = 1 := rfl
lemma qPoch_succ (x q : K) (n : ℕ) : qPoch x q (n + 1) = qPoch x q n * (1 - x * q ^ n) := rfl

@[simp] lemma qfac_zero (q : K) : qfac q 0 = 1 := rfl
lemma qfac_succ (q : K) (n : ℕ) : qfac q (n + 1) = qfac q n * (1 - q ^ (n + 1)) := by
  simp [qfac, qPoch_succ, pow_succ, mul_comm]

/-- `q` is not a root of unity. -/
def NotRootOfUnity (q : K) : Prop := ∀ n : ℕ, 1 ≤ n → q ^ n ≠ 1

lemma one_sub_pow_ne_zero {q : K} (hq : NotRootOfUnity q) {n : ℕ} (hn : 1 ≤ n) :
    (1 : K) - q ^ n ≠ 0 := by
  intro h; exact hq n hn (by linear_combination -h)

lemma qfac_ne_zero {q : K} (hq : NotRootOfUnity q) (n : ℕ) : qfac q n ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qfac_succ]; exact mul_ne_zero ih (one_sub_pow_ne_zero hq (by omega))

/-- Gaussian binomial with integer lower index. -/
noncomputable def qbinZ (q : K) (n : ℕ) (k : ℤ) : K :=
  if 0 ≤ k ∧ k ≤ n then qfac q n / (qfac q k.toNat * qfac q (n - k.toNat)) else 0

lemma qbinZ_of_nat {q : K} {n k : ℕ} (hk : k ≤ n) :
    qbinZ q n (k : ℤ) = qfac q n / (qfac q k * qfac q (n - k)) := by
  simp [qbinZ, hk]

lemma qbinZ_of_neg {q : K} {n : ℕ} {k : ℤ} (hk : k < 0) : qbinZ q n k = 0 := by
  simp [qbinZ]; intro h; omega

lemma qbinZ_of_gt {q : K} {n : ℕ} {k : ℤ} (hk : (n : ℤ) < k) : qbinZ q n k = 0 := by
  simp [qbinZ]; intro _; omega

/-- Absorption at the bottom: `(1 - q^{n+1}) [n,k] = (1 - q^{k+1}) [n+1,k+1]`. -/
lemma absorb_bottom {q : K} (hq : NotRootOfUnity q) (n : ℕ) (k : ℤ) :
    (1 - q ^ (n + 1)) * qbinZ q n k = (1 - q ^ (k + 1)) * qbinZ q (n + 1) (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | hk | hk
  · rw [qbinZ_of_neg (by omega), qbinZ_of_neg (by omega)]; ring
  · subst hk; rw [qbinZ_of_neg (by omega)]; simp
  · rcases le_or_gt k n with hkn | hkn
    · obtain ⟨k, rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
      have hkn' : k ≤ n := by exact_mod_cast hkn
      have e : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [qbinZ_of_nat hkn', e, qbinZ_of_nat (by omega)]
      have h1 : n + 1 - (k + 1) = n - k := by omega
      rw [h1, qfac_succ q n, qfac_succ q k]
      rw [zpow_natCast]
      have h2 := qfac_ne_zero hq k
      have h3 := qfac_ne_zero hq (n - k)
      have h4 := one_sub_pow_ne_zero hq (n := k + 1) (by omega)
      field_simp
    · rw [qbinZ_of_gt hkn, qbinZ_of_gt (by push_cast; omega)]; ring

/-- Absorption at the top: `(1 - q^{n+1}) [n,k] = (1 - q^{n+1-k}) [n+1,k]`. -/
lemma absorb_top {q : K} (hq : NotRootOfUnity q) (n : ℕ) (k : ℤ) :
    (1 - q ^ (n + 1)) * qbinZ q n k = (1 - q ^ ((n : ℤ) + 1 - k)) * qbinZ q (n + 1) k := by
  rcases lt_or_ge k 0 with hk | hk
  · rw [qbinZ_of_neg hk, qbinZ_of_neg hk]; ring
  · rcases lt_trichotomy k ((n : ℤ) + 1) with hkn | hkn | hkn
    · obtain ⟨k, rfl⟩ : ∃ k' : ℕ, k = k' := ⟨k.toNat, by omega⟩
      have hkn' : k ≤ n := by omega
      rw [qbinZ_of_nat hkn', qbinZ_of_nat (by omega)]
      have h1 : n + 1 - k = (n - k) + 1 := by omega
      have e : ((n : ℤ) + 1 - k) = ((n - k + 1 : ℕ) : ℤ) := by omega
      rw [e, zpow_natCast, h1, qfac_succ q n, qfac_succ q (n - k)]
      have h2 := qfac_ne_zero hq k
      have h3 := qfac_ne_zero hq (n - k)
      have h4 := one_sub_pow_ne_zero hq (n := n - k + 1) (by omega)
      field_simp
    · subst hkn; rw [qbinZ_of_gt (by omega)]; simp
    · rw [qbinZ_of_gt (by omega), qbinZ_of_gt (by push_cast; omega)]; ring

end QPent
