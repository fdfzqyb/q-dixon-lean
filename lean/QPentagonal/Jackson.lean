import QPentagonal.TheoremA

/-!
# Jackson's terminating very-well-poised `6φ5` summation

We prove `JacksonSum q` for every `q` that is not a root of unity, by the WZ method.
With `t(N,i)` the `i`-th term of the sum, `X = α q^{N+1}`,
`A = (1 - X/β)(1 - X/γ)` and `B = (1 - X)(1 - X/(βγ))`, we have
  `A t(N+1,i) - B t(N,i) = g(N,i+1) - g(N,i)`
with the certificate (`g(N,0) = 0`)
  `g(N,k+1) = (αq)_k (β)_{k+1} (γ)_{k+1} (q^{-N})_k /
      ((q)_k (αq/β)_k (αq/γ)_k (αq^{N+2})_k) · (α q^{N+1}/(βγ))^{k+1}`.
Summing over `i` gives `A S(N+1) = B S(N)`, which is the recurrence of the right-hand side.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- The `i`-th term of Jackson's sum. -/
noncomputable def tJ (q α β γ : K) (N i : ℕ) : K :=
  Wf q α i * (qPoch β q i * qPoch γ q i * qPoch (q ^ N)⁻¹ q i) /
    (qPoch (α * q / β) q i * qPoch (α * q / γ) q i * qPoch (α * q ^ (N + 1)) q i) *
    (α * q ^ (N + 1) / (β * γ)) ^ i

/-- The WZ certificate. -/
noncomputable def gJ (q α β γ : K) (N : ℕ) : ℕ → K
  | 0 => 0
  | k + 1 => qPoch (α * q) q k * qPoch β q (k + 1) * qPoch γ q (k + 1) * qPoch (q ^ N)⁻¹ q k /
      (qfac q k * qPoch (α * q / β) q k * qPoch (α * q / γ) q k * qPoch (α * q ^ (N + 2)) q k) *
      (α * q ^ (N + 1) / (β * γ)) ^ (k + 1)

lemma qPoch_ne_zero' {x q : K} {k : ℕ} (h : ∀ t < k, 1 - x * q ^ t ≠ 0) : qPoch x q k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [qPoch_succ]
    exact mul_ne_zero (ih fun t ht => h t (by omega)) (h k (by omega))

lemma tJ_zero (q α β γ : K) (N : ℕ) : tJ q α β γ N 0 = 1 := by simp [tJ, Wf]

/-- The WZ identity at `i = 0`. -/
lemma wz_zero {q α β γ : K} (hβ : β ≠ 0) (hγ : γ ≠ 0) (N : ℕ) :
    (1 - α * q ^ (N + 1) / β) * (1 - α * q ^ (N + 1) / γ) * tJ q α β γ (N + 1) 0
      - (1 - α * q ^ (N + 1)) * (1 - α * q ^ (N + 1) / (β * γ)) * tJ q α β γ N 0
      = gJ q α β γ N 1 - gJ q α β γ N 0 := by
  simp only [tJ_zero, gJ, qPoch_succ, qPoch_zero, qfac_zero, pow_zero, zero_add, pow_one]
  have hβγ := mul_ne_zero hβ hγ
  field_simp
  ring

/-- The scalar core of the WZ identity (`x = q^N`, `y = q^k`). -/
lemma wz_scalar (α β γ q x y : K) (hq : q ≠ 0) (hx : x ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (l5 : 1 - q * y ≠ 0) (l6 : β - α * q * y ≠ 0) (l7 : γ - α * q * y ≠ 0)
    (l8 : 1 - α * q ^ 2 * x * y ≠ 0) (l9 : 1 - α * q * x ≠ 0) :
    (1 - α * q * x / β) * (1 - α * q * x / γ) *
      ((1 - α * q ^ 2 * y ^ 2) * (1 - (x * q)⁻¹) * (q * y) /
        ((1 - q * y) * ((β - α * q * y) / β) * ((γ - α * q * y) / γ) * (1 - α * q ^ 2 * x * y)))
    - (1 - α * q * x) * (1 - α * q * x / (β * γ)) *
      ((1 - α * q ^ 2 * y ^ 2) * (1 - x⁻¹ * y) /
        ((1 - q * y) * ((β - α * q * y) / β) * ((γ - α * q * y) / γ) * (1 - α * q * x)))
    = (1 - α * q * y) * (1 - β * q * y) * (1 - γ * q * y) * (1 - x⁻¹ * y) * (α * q * x / (β * γ)) /
        ((1 - q * y) * ((β - α * q * y) / β) * ((γ - α * q * y) / γ) * (1 - α * q ^ 2 * x * y)) - 1 := by
  field_simp
  ring

set_option maxHeartbeats 1600000 in
/-- The WZ identity at `i = k + 1`. -/
lemma wz_succ {q α β γ : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (N k : ℕ)
    (h6 : qPoch (α * q / β) q k ≠ 0) (h7 : qPoch (α * q / γ) q k ≠ 0)
    (h8 : qPoch (α * q ^ (N + 2)) q k ≠ 0)
    (l6 : 1 - α * q / β * q ^ k ≠ 0) (l7 : 1 - α * q / γ * q ^ k ≠ 0)
    (l8 : 1 - α * q ^ (N + 2) * q ^ k ≠ 0) (l9 : 1 - α * q ^ (N + 1) ≠ 0) :
    (1 - α * q ^ (N + 1) / β) * (1 - α * q ^ (N + 1) / γ) * tJ q α β γ (N + 1) (k + 1)
      - (1 - α * q ^ (N + 1)) * (1 - α * q ^ (N + 1) / (β * γ)) * tJ q α β γ N (k + 1)
      = gJ q α β γ N (k + 2) - gJ q α β γ N (k + 1) := by
  have hqk : ∀ n : ℕ, q ^ n ≠ 0 := fun n => pow_ne_zero _ hq0
  have h5 := qfac_ne_zero hq k
  have l5 := one_sub_pow_ne_zero hq (n := k + 1) (by omega)
  -- express everything through the index-`k` products
  have e1 : qPoch (q ^ (N + 1))⁻¹ q (k + 1) = (1 - (q ^ (N + 1))⁻¹) * qPoch (q ^ N)⁻¹ q k := by
    rw [qPoch_succ', show (q ^ (N + 1))⁻¹ * q = (q ^ N)⁻¹ by field_simp; ring]
  have e2 : qPoch (α * q ^ (N + 1)) q (k + 1) = (1 - α * q ^ (N + 1)) * qPoch (α * q ^ (N + 2)) q k := by
    rw [qPoch_succ', show α * q ^ (N + 1) * q = α * q ^ (N + 2) by ring]
  have e3 : qPoch (α * q ^ (N + 1 + 1)) q (k + 1) = qPoch (α * q ^ (N + 2)) q k * (1 - α * q ^ (N + 2) * q ^ k) := by
    rw [qPoch_succ]
  have e4 : α * q ^ (N + 1 + 1) / (β * γ) = α * q ^ (N + 1) / (β * γ) * q := by ring
  have e5 : qfac q (k + 1) = qfac q k * (1 - q ^ (k + 1)) := qfac_succ q k
  simp only [tJ, gJ, Wf, if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, e1, e2, e3, e4, e5,
    show k + 2 = k + 1 + 1 from rfl, qPoch_succ (α * q) q k, qPoch_succ β q (k + 1),
    qPoch_succ γ q (k + 1), qPoch_succ (q ^ N)⁻¹ q k, qPoch_succ (α * q / β) q k,
    qPoch_succ (α * q / γ) q k, qPoch_succ (α * q ^ (N + 2)) q k]
  generalize qPoch (α * q) q k = E1
  generalize qPoch β q (k + 1) = Pb
  generalize qPoch γ q (k + 1) = Pc
  generalize qPoch (q ^ N)⁻¹ q k = E4
  generalize qPoch (α * q / β) q k = E6 at h6
  generalize qPoch (α * q / γ) q k = E7 at h7
  generalize qPoch (α * q ^ (N + 2)) q k = E8 at h8
  generalize qfac q k = E5 at h5
  have r6 : 1 - α * q / β * q ^ k = (β - α * q * q ^ k) / β := by field_simp
  have r7 : 1 - α * q / γ * q ^ k = (γ - α * q * q ^ k) / γ := by field_simp
  rw [r6] at l6; rw [r7] at l7
  have l6' : β - α * q * q ^ k ≠ 0 := fun h => l6 (by rw [h, zero_div])
  have l7' : γ - α * q * q ^ k ≠ 0 := fun h => l7 (by rw [h, zero_div])
  rw [r6, r7]
  have l5' : 1 - q * q ^ k ≠ 0 := by rw [← pow_succ']; exact l5
  have l8' : 1 - α * q ^ 2 * q ^ N * q ^ k ≠ 0 := by
    rw [show α * q ^ 2 * q ^ N * q ^ k = α * q ^ (N + 2) * q ^ k by ring]; exact l8
  have l9' : 1 - α * q * q ^ N ≠ 0 := by
    rw [show α * q * q ^ N = α * q ^ (N + 1) by ring]; exact l9
  have S := wz_scalar α β γ q (q ^ N) (q ^ k) hq0 (hqk N) hβ hγ l5' l6' l7' l8' l9'
  simp only [div_eq_mul_inv, mul_inv, inv_inv] at S ⊢
  linear_combination (E1 * Pb * Pc * E4 * (α * q ^ (N + 1) / (β * γ)) ^ (k + 1) /
    (E5 * E6 * E7 * E8)) * S

/-- **Jackson's summation.** -/
theorem jacksonSum {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) : JacksonSum q := by
  intro α β γ N hβ hγ h1 h2
  have hqk : ∀ n : ℕ, q ^ n ≠ 0 := fun n => pow_ne_zero _ hq0
  show ∑ i ∈ range (N + 1), tJ q α β γ N i = _
  induction N with
  | zero => simp [tJ_zero]
  | succ N ih =>
    have ihN := ih (fun s hs hsN => h1 s hs (by omega)) (fun s hs hsN => h2 s hs (by omega))
    -- the WZ identity for every `i ≤ N + 1`
    have wz : ∀ i ∈ range (N + 2),
        (1 - α * q ^ (N + 1) / β) * (1 - α * q ^ (N + 1) / γ) * tJ q α β γ (N + 1) i
          - (1 - α * q ^ (N + 1)) * (1 - α * q ^ (N + 1) / (β * γ)) * tJ q α β γ N i
          = gJ q α β γ N (i + 1) - gJ q α β γ N i := by
      intro i hi
      simp only [Finset.mem_range] at hi
      rcases i with _ | k
      · exact wz_zero hβ hγ N
      · have hb : ∀ s, 1 ≤ s → s ≤ N + 1 → 1 - α * q / β * q ^ (s - 1) ≠ 0 := by
          intro s hs hsN
          rw [show α * q / β * q ^ (s - 1) = α * q ^ s / β by
            rw [show s = s - 1 + 1 by omega, pow_succ]; field_simp; rw [Nat.add_sub_cancel]]
          exact (h1 s hs hsN).1
        have hc : ∀ s, 1 ≤ s → s ≤ N + 1 → 1 - α * q / γ * q ^ (s - 1) ≠ 0 := by
          intro s hs hsN
          rw [show α * q / γ * q ^ (s - 1) = α * q ^ s / γ by
            rw [show s = s - 1 + 1 by omega, pow_succ]; field_simp; rw [Nat.add_sub_cancel]]
          exact (h1 s hs hsN).2
        have ha : ∀ t, t ≤ N + 1 → 1 - α * q ^ (N + 2) * q ^ t ≠ 0 := by
          intro t ht
          rw [mul_assoc, ← pow_add]; exact h2 _ (by omega) (by omega)
        exact wz_succ hq hq0 hβ hγ N k
          (qPoch_ne_zero' fun t ht => by simpa using hb (t + 1) (by omega) (by omega))
          (qPoch_ne_zero' fun t ht => by simpa using hc (t + 1) (by omega) (by omega))
          (qPoch_ne_zero' fun t ht => ha t (by omega))
          (by simpa using hb (k + 1) (by omega) (by omega))
          (by simpa using hc (k + 1) (by omega) (by omega))
          (ha k (by omega)) (h2 (N + 1) (by omega) (by omega))
    have tel := Finset.sum_congr rfl wz
    rw [Finset.sum_range_sub (gJ q α β γ N), Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at tel
    have g0 : gJ q α β γ N (N + 2) = 0 := by
      simp only [gJ, qPoch_inv_pow_zero hq0 N (N + 1) (by omega)]; ring
    have t0 : tJ q α β γ N (N + 1) = 0 := by
      simp only [tJ, qPoch_inv_pow_zero hq0 N (N + 1) (by omega)]; ring
    rw [g0, show gJ q α β γ N 0 = 0 from rfl, Finset.sum_range_succ (tJ q α β γ N), t0, add_zero,
      ihN, sub_zero] at tel
    have hA1 := (h1 (N + 1) (by omega) le_rfl).1
    have hA2 := (h1 (N + 1) (by omega) le_rfl).2
    have hA : (1 - α * q ^ (N + 1) / β) * (1 - α * q ^ (N + 1) / γ) ≠ 0 := mul_ne_zero hA1 hA2
    have hS1 : ∑ i ∈ range (N + 1 + 1), tJ q α β γ (N + 1) i =
        (1 - α * q ^ (N + 1)) * (1 - α * q ^ (N + 1) / (β * γ)) *
          (qPoch (α * q) q N * qPoch (α * q / (β * γ)) q N /
            (qPoch (α * q / β) q N * qPoch (α * q / γ) q N)) /
          ((1 - α * q ^ (N + 1) / β) * (1 - α * q ^ (N + 1) / γ)) := by
      rw [eq_div_iff hA]; linear_combination tel
    rw [hS1]
    simp only [qPoch_succ, div_eq_mul_inv, mul_inv]
    ring

end QPent
