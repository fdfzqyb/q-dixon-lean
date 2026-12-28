import QPentagonal.TheoremA
import QPentagonal.Connection2

/-!
# Theorem B from Jackson's 6φ5 summation

We prove `JacksonSum q → ThmB q`, following §5 of the paper:
pair `j` with `1 - j`, expand `h_j(qz)` by Lemma 2, interchange, and evaluate the inner sums
by Jackson's summation with `α = q^{2m+1}`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-! ### The half-integer-centred Dixon product -/

/-- `F'(j) = [a+b+1,a+j][b+c+1,b+j][c+a+1,c+j]`. -/
noncomputable def Fd1 (q : K) (a b c : ℕ) (j : ℤ) : K :=
  qbinZ q (a + b + 1) ((a : ℤ) + j) * qbinZ q (b + c + 1) ((b : ℤ) + j) *
    qbinZ q (c + a + 1) ((c : ℤ) + j)

lemma qbinZ_eq_rq1 (q : K) (A B : ℕ) (j : ℤ) :
    qbinZ q (A + B + 1) ((A : ℤ) + j) =
      qfac q (A + B + 1) * rq q ((A : ℤ) + j) * rq q ((B : ℤ) + 1 - j) := by
  rw [show A + B + 1 = A + (B + 1) by ring, qbinZ_eq_rq]; push_cast; ring_nf

lemma Fd1_eq (q : K) (a b c : ℕ) (j : ℤ) :
    Fd1 q a b c j = qfac q (a + b + 1) * qfac q (b + c + 1) * qfac q (c + a + 1) *
      (rq q (a + j) * rq q (a + 1 - j) * (rq q (b + j) * rq q (b + 1 - j)) *
        (rq q (c + j) * rq q (c + 1 - j))) := by
  rw [Fd1, qbinZ_eq_rq1, qbinZ_eq_rq1, qbinZ_eq_rq1]; ring

lemma Fd1_reflect (q : K) (a b c : ℕ) (j : ℤ) : Fd1 q a b c (1 - j) = Fd1 q a b c j := by
  rw [Fd1_eq, Fd1_eq]
  have e1 : ∀ L : ℤ, L + (1 - j) = L + 1 - j := fun L => by ring
  have e2 : ∀ L : ℤ, L + 1 - (1 - j) = L + j := fun L => by ring
  simp only [e1, e2]
  ring

lemma Fd1_succ {q : K} (hq : NotRootOfUnity q) (a b c j : ℕ) :
    Fd1 q a b c ((j : ℤ) + 1) = Fd1 q a b c j *
      ((1 - q ^ ((a : ℤ) + 1 - j)) * (1 - q ^ ((b : ℤ) + 1 - j)) * (1 - q ^ ((c : ℤ) + 1 - j))) /
      ((1 - q ^ (a + j + 1)) * (1 - q ^ (b + j + 1)) * (1 - q ^ (c + j + 1))) := by
  rw [Fd1_eq, Fd1_eq]
  have s : ∀ L : ℕ, rq q ((L : ℤ) + ((j : ℤ) + 1)) = rq q ((L : ℤ) + j) / (1 - q ^ (L + j + 1)) := by
    intro L
    rw [show (L : ℤ) + ((j : ℤ) + 1) = ((L + j : ℕ) : ℤ) + 1 by push_cast; ring, rq_succ' hq]
    push_cast; ring_nf
  have p : ∀ L : ℕ, rq q ((L : ℤ) + 1 - ((j : ℤ) + 1)) =
      rq q ((L : ℤ) + 1 - j) * (1 - q ^ ((L : ℤ) + 1 - j)) := by
    intro L
    rw [show (L : ℤ) + 1 - ((j : ℤ) + 1) = ((L : ℤ) + 1 - j) - 1 by ring, rq_pred hq]
  rw [s a, s b, s c, p a, p b, p c]
  simp only [div_eq_mul_inv, mul_inv]
  ring_nf

lemma Fd1_zero_of_gt (q : K) (a b c : ℕ) (n : ℤ) (h : (min a (min b c) : ℤ) + 1 < n) :
    Fd1 q a b c n = 0 := by
  rw [Fd1_eq]
  rcases (show (a : ℤ) + 1 < n ∨ (b : ℤ) + 1 < n ∨ (c : ℤ) + 1 < n by omega) with h | h | h
  · rw [rq_neg (t := (a : ℤ) + 1 - n) (by omega)]; ring
  · rw [rq_neg (t := (b : ℤ) + 1 - n) (by omega)]; ring
  · rw [rq_neg (t := (c : ℤ) + 1 - n) (by omega)]; ring

lemma Fd1_zero_of_lt (q : K) (a b c : ℕ) (n : ℤ) (h : n < -(a : ℤ)) : Fd1 q a b c n = 0 := by
  rw [Fd1_eq, rq_neg (t := (a : ℤ) + n) (by omega)]; ring

/-! ### Connection coefficients `B'` at the diagonal and shifted -/

lemma pw_Dm {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m : ℕ) :
    pw q ((m + 1 : ℕ) : ℤ) * (Dm q m * qfac q (2 * m + 1)) = -q ^ ((m + 1) * (2 * m + 1)) := by
  induction m with
  | zero =>
    have h1 := one_sub_pow_ne_zero hq (n := 1) le_rfl
    simp only [pow_one] at h1
    simp [pw, Dm, qfac, qPoch_succ]
    field_simp
  | succ m ih =>
    have h1 := one_sub_pow_ne_zero hq (n := 2 * m + 2) (by omega)
    have h2 := one_sub_pow_ne_zero hq (n := 2 * m + 3) (by omega)
    calc pw q ((m + 1 + 1 : ℕ) : ℤ) * (Dm q (m + 1) * qfac q (2 * (m + 1) + 1))
        = (q ^ (3 * (m + 1) + 1) * q ^ (m + 1)) *
            (pw q ((m + 1 : ℕ) : ℤ) * (Dm q m * qfac q (2 * m + 1))) := by
          rw [show ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring, pw_succ q hq0,
            show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, qfac_succ, qfac_succ]
          simp only [Dm]
          rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, show 2 * m + 2 + 1 = 2 * m + 3 by ring]
          field_simp
      _ = -q ^ ((m + 1 + 1) * (2 * (m + 1) + 1)) := by rw [ih]; ring

lemma Bp_diag {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m : ℕ) :
    Bp q (m + 1) m = Dm q m * qfac q (2 * m + 1) / q ^ ((m + 1) * m) := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  simp only [Bp]
  rw [show q ^ (m + 1) / q ^ m = q ^ (0 + 1) by field_simp; ring, qPoch_pow hq, qfac_succ]
  simp only [qfac_zero, zero_add, div_one]
  field_simp
  ring

/-- `pw(m+1) B'(m+1,m) / q^{m+1} = -q^{m(m+1)}`. -/
lemma pw_Bp {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m : ℕ) :
    pw q ((m + 1 : ℕ) : ℤ) * Bp q (m + 1) m / q ^ (m + 1) = -q ^ (m * (m + 1)) := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  have key := pw_Dm hq hq0 m
  rw [Bp_diag hq hq0]
  calc pw q ((m + 1 : ℕ) : ℤ) * (Dm q m * qfac q (2 * m + 1) / q ^ ((m + 1) * m)) / q ^ (m + 1)
      = (pw q ((m + 1 : ℕ) : ℤ) * (Dm q m * qfac q (2 * m + 1))) / (q ^ ((m + 1) * m) * q ^ (m + 1)) := by
        ring
    _ = _ := by
        rw [key]
        field_simp
        ring

lemma Bp_shift {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m i : ℕ) :
    Bp q (m + 1 + i) m = Bp q (m + 1) m * Wf q (q ^ (2 * m + 1)) i / q ^ ((m + 1) * i) := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  rcases i with _ | i
  · simp [Wf]
  simp only [Bp, Wf, if_neg (Nat.succ_ne_zero _)]
  rw [show q ^ (m + 1 + (i + 1)) / q ^ m = q ^ (i + 1 + 1) by field_simp; ring,
    show q ^ (m + 1) / q ^ m = q ^ (0 + 1) by field_simp; ring,
    show q ^ (2 * m + 1) * q = q ^ (2 * m + 1 + 1) by ring,
    qPoch_pow hq, qPoch_pow hq, qPoch_pow hq, show i + 1 - 1 = i by omega,
    show i + 1 + 2 * m = 2 * m + 1 + i by ring, qfac_succ q (2 * m)]
  simp only [qfac_zero, zero_add]
  have := qfac_ne_zero hq (2 * m)
  have := qfac_ne_zero hq (2 * m + 1 + i)
  have := qfac_ne_zero hq (i + 1)
  have := one_sub_pow_ne_zero hq (n := 2 * m + 1) (by omega)
  field_simp
  ring

/-! ### Term ratios -/

/-- The common ratio of consecutive terms. -/
noncomputable def rhoB (q : K) (m a' b' c' i : ℕ) : K :=
  ((1 - (q ^ a')⁻¹ * q ^ i) * (1 - (q ^ b')⁻¹ * q ^ i) * (1 - (q ^ c')⁻¹ * q ^ i)) /
    ((1 - q ^ (a' + 2 * m + 2) * q ^ i) * (1 - q ^ (b' + 2 * m + 2) * q ^ i) *
      (1 - q ^ (c' + 2 * m + 2) * q ^ i)) * q ^ (a' + b' + c' + 2 * m + 2)

/-- Left side: the shifted terms of the inner sum (without the connection coefficient). -/
noncomputable def XB (q : K) (m a' b' c' i : ℕ) : K :=
  pw q ((m + 1 + i : ℕ) : ℤ) * Fd1 q (m + a') (m + b') (m + c') ((m + 1 + i : ℕ) : ℤ) /
    q ^ (m + 1 + i) / q ^ ((m + 1) * i)

/-- Right side: the first term times the Jackson series term. -/
noncomputable def YB (q : K) (m a' b' c' i : ℕ) : K :=
  pw q ((m + 1 : ℕ) : ℤ) * Fd1 q (m + a') (m + b') (m + c') ((m + 1 : ℕ) : ℤ) / q ^ (m + 1) *
    (qPoch (q ^ a')⁻¹ q i * qPoch (q ^ b')⁻¹ q i * qPoch (q ^ c')⁻¹ q i) /
    (qPoch (q ^ (a' + 2 * m + 2)) q i * qPoch (q ^ (b' + 2 * m + 2)) q i *
      qPoch (q ^ (c' + 2 * m + 2)) q i) * (q ^ (a' + b' + c' + 2 * m + 2)) ^ i

set_option maxHeartbeats 1600000 in
lemma XB_succ {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m a' b' c' i : ℕ) :
    XB q m a' b' c' (i + 1) = XB q m a' b' c' i * rhoB q m a' b' c' i := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  unfold XB rhoB
  rw [show ((m + 1 + (i + 1) : ℕ) : ℤ) = ((m + 1 + i : ℕ) : ℤ) + 1 by push_cast; ring,
    pw_succ q hq0, Fd1_succ hq]
  have z : ∀ L : ℕ, q ^ (((m + L : ℕ) : ℤ) + 1 - ((m + 1 + i : ℕ) : ℤ)) = q ^ L / q ^ i := by
    intro L
    rw [show (((m + L : ℕ) : ℤ) + 1 - ((m + 1 + i : ℕ) : ℤ)) = (L : ℤ) - (i : ℤ) by push_cast; ring,
      zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
  rw [z a', z b', z c']
  have w : ∀ L : ℕ, q ^ (m + L + (m + 1 + i) + 1) = q ^ (L + 2 * m + 2) * q ^ i := by
    intro L; rw [← pow_add]; congr 1; ring
  rw [w a', w b', w c']
  have v : ∀ L : ℕ, 1 - q ^ L / q ^ i = -(q ^ L / q ^ i) * (1 - (q ^ L)⁻¹ * q ^ i) := by
    intro L; field_simp; ring
  rw [v a', v b', v c']
  have f1 : 1 - q ^ (a' + 2 * m + 2) * q ^ i ≠ 0 := by
    rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
  have f2 : 1 - q ^ (b' + 2 * m + 2) * q ^ i ≠ 0 := by
    rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
  have f3 : 1 - q ^ (c' + 2 * m + 2) * q ^ i ≠ 0 := by
    rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
  field_simp
  ring

lemma YB_succ (q : K) (m a' b' c' i : ℕ) :
    YB q m a' b' c' (i + 1) = YB q m a' b' c' i * rhoB q m a' b' c' i := by
  unfold YB rhoB
  simp only [qPoch_succ, div_eq_mul_inv, mul_inv]
  ring

lemma XB_eq_YB {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m a' b' c' i : ℕ) :
    XB q m a' b' c' i = YB q m a' b' c' i := by
  induction i with
  | zero => simp [XB, YB]
  | succ i ih => rw [XB_succ hq hq0, YB_succ, ih]

/-! ### The inner sums -/

/-- `G(n) = -pw(n+1) F'(n+1) / q^{n+1}`. -/
noncomputable def Gb (q : K) (a b c n : ℕ) : K :=
  -pw q ((n + 1 : ℕ) : ℤ) * Fd1 q a b c ((n + 1 : ℕ) : ℤ) / q ^ (n + 1)

/-- The `m`-th inner sum `U'_m`. -/
noncomputable def Up (q : K) (R a b c m : ℕ) : K :=
  ∑ n ∈ range R, Gb q a b c n * Bp q (n + 1) m

lemma Up_shift {q : K} (hq0 : q ≠ 0) (R a b c m : ℕ) (h : m ≤ R) :
    Up q R a b c m = ∑ i ∈ range (R - m), Gb q a b c (m + i) * Bp q (m + 1 + i) m := by
  unfold Up
  conv_lhs => rw [show R = m + (R - m) by omega]
  rw [Finset.sum_range_add]
  have : ∑ n ∈ range m, Gb q a b c n * Bp q (n + 1) m = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [Bp_eq_zero hq0 (by omega) (by simp at hn; omega), mul_zero]
  rw [this, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show m + i + 1 = m + 1 + i by ring]

/-- Evaluation of the inner sums by Jackson's summation (`α = q^{2m+1}`). -/
theorem Up_eval {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q)
    (a b c m : ℕ) (hm : m ≤ min a (min b c)) :
    Up q (a + b + c + 1) a b c m = q ^ (m * (m + 1)) * (qfac q (a + b + c + 1 - m) /
      (qfac q (2 * m + 1) * qfac q (a - m) * qfac q (b - m) * qfac q (c - m))) := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  obtain ⟨a', rfl⟩ : ∃ a', a = m + a' := ⟨a - m, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = m + b' := ⟨b - m, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = m + c' := ⟨c - m, by omega⟩
  rw [Up_shift hq0 _ _ _ _ m (by omega)]
  set α := q ^ (2 * m + 1) with hα
  set β := (q ^ a')⁻¹ with hβ
  set γ := (q ^ b')⁻¹ with hγ
  have hαβ : α * q / β = q ^ (a' + 2 * m + 2) := by rw [hα, hβ]; field_simp; ring
  have hαγ : α * q / γ = q ^ (b' + 2 * m + 2) := by rw [hα, hγ]; field_simp; ring
  have hαN : α * q ^ (c' + 1) = q ^ (c' + 2 * m + 2) := by rw [hα]; ring
  have harg : α * q ^ (c' + 1) / (β * γ) = q ^ (a' + b' + c' + 2 * m + 2) := by
    rw [hα, hβ, hγ]; field_simp; ring
  set J : ℕ → K := fun i => Wf q α i * (qPoch β q i * qPoch γ q i * qPoch (q ^ c')⁻¹ q i) /
        (qPoch (α * q / β) q i * qPoch (α * q / γ) q i * qPoch (α * q ^ (c' + 1)) q i) *
        (α * q ^ (c' + 1) / (β * γ)) ^ i with hJdef
  have hp := pw_Bp hq hq0 m
  have step : ∀ i, Gb q (m + a') (m + b') (m + c') (m + i) * Bp q (m + 1 + i) m =
      q ^ (m * (m + 1)) * Fd1 q (m + a') (m + b') (m + c') ((m + 1 : ℕ) : ℤ) * J i := by
    intro i
    have hX := XB_eq_YB hq hq0 m a' b' c' i
    unfold XB YB at hX
    rw [Bp_shift hq hq0 m i, hJdef]
    simp only []
    rw [harg, hαβ, hαγ, hαN, hβ, hγ]
    unfold Gb
    rw [show m + i + 1 = m + 1 + i by ring]
    calc -pw q ((m + 1 + i : ℕ) : ℤ) * Fd1 q (m + a') (m + b') (m + c') ((m + 1 + i : ℕ) : ℤ) /
          q ^ (m + 1 + i) * (Bp q (m + 1) m * Wf q α i / q ^ ((m + 1) * i))
        = -(pw q ((m + 1 + i : ℕ) : ℤ) * Fd1 q (m + a') (m + b') (m + c') ((m + 1 + i : ℕ) : ℤ) /
          q ^ (m + 1 + i) / q ^ ((m + 1) * i)) * Bp q (m + 1) m * Wf q α i := by ring
      _ = _ := by
        rw [hX, show q ^ (m * (m + 1)) = -(pw q ((m + 1 : ℕ) : ℤ) * Bp q (m + 1) m / q ^ (m + 1)) by
          rw [hp]; ring]
        ring
  rw [Finset.sum_congr rfl fun i _ => step i, ← Finset.mul_sum]
  have trunc : ∑ i ∈ range (m + a' + (m + b') + (m + c') + 1 - m), J i =
      ∑ i ∈ range (c' + 1), J i := by
    symm
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i _ hi
      simp only [Finset.mem_range, not_lt] at hi
      simp only [hJdef, qPoch_inv_pow_zero hq0 c' i (by omega)]
      ring
  rw [trunc]
  have hJ' := hJ α β γ c' (inv_ne_zero (hqk _)) (inv_ne_zero (hqk _))
    (fun s hs _ => by
      simp only [hα, hβ, hγ, div_inv_eq_mul, ← pow_add]
      exact ⟨one_sub_pow_ne_zero hq (by omega), one_sub_pow_ne_zero hq (by omega)⟩)
    (fun s hs _ => by simp only [hα, ← pow_add]; exact one_sub_pow_ne_zero hq (by omega))
  rw [hJ']
  have hαq : α * q = q ^ (2 * m + 1 + 1) := by rw [hα]; ring
  have hαβγ : α * q / (β * γ) = q ^ (a' + b' + 2 * m + 1 + 1) := by
    rw [hα, hβ, hγ]; field_simp; ring
  rw [hαβγ, hαβ, hαγ, hαq, show a' + 2 * m + 2 = a' + 2 * m + 1 + 1 by ring,
    show b' + 2 * m + 2 = b' + 2 * m + 1 + 1 by ring,
    qPoch_pow hq, qPoch_pow hq, qPoch_pow hq, qPoch_pow hq]
  rw [Fd1, show ((m + a' : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + a' + (m + 1) : ℕ) : ℤ) by push_cast; ring,
    show ((m + b' : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + b' + (m + 1) : ℕ) : ℤ) by push_cast; ring,
    show ((m + c' : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ) = ((m + c' + (m + 1) : ℕ) : ℤ) by push_cast; ring,
    qbinZ_of_nat (n := m + a' + (m + b') + 1) (k := m + a' + (m + 1)) (by omega),
    qbinZ_of_nat (n := m + b' + (m + c') + 1) (k := m + b' + (m + 1)) (by omega),
    qbinZ_of_nat (n := m + c' + (m + a') + 1) (k := m + c' + (m + 1)) (by omega),
    show m + a' + (m + b') + 1 - (m + a' + (m + 1)) = b' by omega,
    show m + b' + (m + c') + 1 - (m + b' + (m + 1)) = c' by omega,
    show m + c' + (m + a') + 1 - (m + c' + (m + 1)) = a' by omega,
    show m + a' + (m + b') + (m + c') + 1 - m = a' + b' + c' + 2 * m + 1 by omega,
    show m + a' - m = a' by omega, show m + b' - m = b' by omega, show m + c' - m = c' by omega]
  have hf := qfac_ne_zero hq
  field_simp [hf]
  ring_nf

lemma Up_zero {q : K} (hq0 : q ≠ 0) (R a b c m : ℕ) (h : min a (min b c) < m) :
    Up q R a b c m = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rcases lt_or_ge n m with hn | hn
  · rw [Bp_eq_zero hq0 (by omega) (by omega), mul_zero]
  · unfold Gb
    rw [Fd1_zero_of_gt q a b c _ (by push_cast; omega)]
    ring

/-! ### Assembly -/

lemma sum_Icc_split1 (f : ℤ → K) (R : ℕ) :
    ∑ j ∈ Icc (-(R : ℤ)) R, f j = f (-(R : ℤ)) + ∑ i ∈ range R, (f ((i : ℤ) + 1) + f (-(i : ℤ))) := by
  rw [sum_Icc_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := Finset.sum_range_succ' (fun i : ℕ => f (-(i : ℤ))) R
  have h2 := Finset.sum_range_succ (fun i : ℕ => f (-(i : ℤ))) R
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, neg_zero] at h1 h2
  linear_combination h2 - h1

/-- Pairing `j = n+1` with `1 - j = -n`. -/
lemma pair_B {q z : K} (hq0 : q ≠ 0) (hz : z ≠ 0) (a b c n : ℕ) :
    pw q ((n + 1 : ℕ) : ℤ) * z ^ ((n + 1 : ℕ) : ℤ) * Fd1 q a b c ((n + 1 : ℕ) : ℤ) +
      pw q (-(n : ℤ)) * z ^ (-(n : ℤ)) * Fd1 q a b c (-(n : ℤ)) =
      (1 - q * z) * (Gb q a b c n * hS (q * z) (n + 1)) := by
  have hF : Fd1 q a b c (-(n : ℤ)) = Fd1 q a b c ((n + 1 : ℕ) : ℤ) := by
    rw [← Fd1_reflect]; congr 1; push_cast; ring
  rw [hF, pw_neg_nat q hq0, zpow_neg, zpow_natCast, zpow_natCast]
  unfold Gb hS
  rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 1 - 1 = n by omega]
  have hg := geom_sum_mul (q * z) (2 * n + 1)
  set S := ∑ i ∈ range (2 * n + 1), (q * z) ^ i
  have key : S / (q * z) ^ n * (1 - q * z) = (1 - (q * z) ^ (2 * n + 1)) / (q * z) ^ n := by
    rw [div_mul_eq_mul_div]; congr 1; linear_combination -hg
  rw [mul_comm (1 - q * z),
    mul_assoc (-pw q ((n + 1 : ℕ) : ℤ) * Fd1 q a b c ((n + 1 : ℕ) : ℤ) / q ^ (n + 1)), key]
  have hp : pw q ((n + 1 : ℕ) : ℤ) = -q ^ (3 * n + 1) * pw q n := by
    rw [show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]; exact pw_succ q hq0 n
  rw [hp]
  field_simp
  ring

/-- The sum equals `(1 - qz) ∑_m U'_m ψ_m(qz)`. -/
lemma dixonSum_eq_Up {q z : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hz : z ≠ 0)
    (R a b c : ℕ) (hR : a < R) :
    dixonSum q z R a b c 1 1 1 = (1 - q * z) * ∑ m ∈ range R, Up q R a b c m * psiC q (q * z) m := by
  have hqz : q * z ≠ 0 := mul_ne_zero hq0 hz
  have h1 : dixonSum q z R a b c 1 1 1 = ∑ j ∈ Icc (-(R : ℤ)) R, pw q j * z ^ j * Fd1 q a b c j := by
    unfold dixonSum Fd1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, sum_Icc_split1, Fd1_zero_of_lt q a b c _ (by omega), mul_zero, zero_add]
  have h2 : ∀ i : ℕ, pw q ((i : ℤ) + 1) * z ^ ((i : ℤ) + 1) * Fd1 q a b c ((i : ℤ) + 1) +
      pw q (-(i : ℤ)) * z ^ (-(i : ℤ)) * Fd1 q a b c (-(i : ℤ)) =
      (1 - q * z) * (Gb q a b c i * hS (q * z) (i + 1)) := by
    intro i
    rw [show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; ring]
    exact pair_B hq0 hz a b c i
  rw [Finset.sum_congr rfl fun i _ => h2 i, ← Finset.mul_sum]
  congr 1
  unfold Up
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [lemma2 hq hq0 hqz (i + 1) (by omega), Finset.mul_sum]
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm; simp only [Finset.mem_range] at hm hi ⊢; omega
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    rw [Bp_eq_zero hq0 (by omega) hm.2]; ring
  · intro m _; ring

/-- **Theorem B follows from Jackson's summation.** -/
theorem thmB_of_jackson {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q) :
    ThmB q := by
  intro z hz a b c
  rw [dixonSum_eq_Up hq hq0 hz _ a b c (by omega), rhsB]
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    rw [Up_zero hq0 _ a b c m (by omega), zero_mul]
  · intro m hm
    simp only [Finset.mem_range] at hm
    rw [Up_eval hq hq0 hJ a b c m (by omega), psiC,
      show q * (q * z) = q ^ 2 * z by ring, show q / (q * z) = 1 / z by field_simp]

end QPent
