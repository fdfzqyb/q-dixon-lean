import QPentagonal.Auxiliary

/-!
# Theorem A from Jackson's 6φ5 summation

We prove `JacksonSum q → ThmA q`. `JacksonSum` is the terminating very-well-poised
${}_6\phi_5$ summation of Jackson (Gasper–Rahman, *Basic Hypergeometric Series*, (II.21)),
stated with the well-poised factor written as `Wf` so that it is meaningful at `α = 1`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- Jackson's terminating very-well-poised `6φ5` summation (Gasper–Rahman (II.21)).
The non-vanishing hypotheses say that no denominator vanishes; they are stated for all
exponents up to the top one, so that the statement is inductive in `N`.
It is proved in `QPentagonal/Jackson.lean` (`jacksonSum`). -/
def JacksonSum (q : K) : Prop :=
  ∀ (α β γ : K) (N : ℕ), β ≠ 0 → γ ≠ 0 →
    (∀ s : ℕ, 1 ≤ s → s ≤ N → 1 - α * q ^ s / β ≠ 0 ∧ 1 - α * q ^ s / γ ≠ 0) →
    (∀ s : ℕ, 1 ≤ s → s ≤ 2 * N + 1 → 1 - α * q ^ s ≠ 0) →
    ∑ i ∈ range (N + 1), Wf q α i * (qPoch β q i * qPoch γ q i * qPoch (q ^ N)⁻¹ q i) /
        (qPoch (α * q / β) q i * qPoch (α * q / γ) q i * qPoch (α * q ^ (N + 1)) q i) *
        (α * q ^ (N + 1) / (β * γ)) ^ i
      = qPoch (α * q) q N * qPoch (α * q / (β * γ)) q N /
        (qPoch (α * q / β) q N * qPoch (α * q / γ) q N)

/-! ### Shifted connection coefficients -/

lemma Bc_shift {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m i : ℕ) (hm : 1 ≤ m) :
    Bc q (m + i) m = Bc q m m * Wf q (q ^ (2 * m)) i / q ^ (m * i) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rcases i with _ | i
  · simp [Wf]
  simp only [Bc, if_neg (Nat.succ_ne_zero _), Wf, if_neg (Nat.succ_ne_zero _)]
  have e1 : q ^ (m + 1 + (i + 1)) * q / q ^ (m + 1) = q ^ (i + 1 + 1) := by
    field_simp; ring
  have e2 : q ^ (m + 1) * q / q ^ (m + 1) = q ^ (0 + 1) := by rw [zero_add, pow_one]; field_simp
  have e3 : q ^ (2 * (m + 1)) * q = q ^ (2 * (m + 1) + 1) := by ring
  rw [e1, e2, e3, qPoch_pow hq, qPoch_pow hq, qPoch_pow hq,
    show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show i + 1 - 1 = i by omega,
    show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qfac_succ q (2 * m + 1),
    show i + 1 + (2 * m + 1) = 2 * m + 1 + 1 + i by ring]
  have := qfac_ne_zero hq (2 * m + 1)
  have := qfac_ne_zero hq (i + 1)
  have := one_sub_pow_ne_zero hq (n := 2 * m + 1 + 1) (by omega)
  simp only [qfac_zero, zero_add]
  field_simp
  ring

lemma Bc_shift0 {q : K} (hq : NotRootOfUnity q) (i : ℕ) (hi : 1 ≤ i) :
    Bc q i 0 = Wf q 1 i := by
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  unfold Bc; rw [if_pos rfl]
  simp only [Wf, if_neg (Nat.succ_ne_zero _), one_mul, Nat.add_sub_cancel]
  rw [show qPoch q q i = qfac q i from rfl, qfac_succ]
  have := qfac_ne_zero hq i
  have := one_sub_pow_ne_zero hq (n := i + 1) (by omega)
  field_simp
  ring

/-- `pw(m) · B(m,m) = q^{m^2}` (with `B(0,0) := 1`). -/
lemma pw_Bmm {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m : ℕ) (hm : 1 ≤ m) :
    pw q m * Bc q m m = q ^ (m * m) := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have key := pw_Cm hq hq0 (m + 1)
  simp only [Bc, if_neg (Nat.succ_ne_zero _)]
  have e2 : q ^ (m + 1) * q / q ^ (m + 1) = q ^ (0 + 1) := by rw [zero_add, pow_one]; field_simp
  rw [e2, qPoch_pow hq, show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qfac_succ] at key
  simp only [qfac_zero, zero_add]
  field_simp
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
  linear_combination key

/-! ### Ratio of consecutive Dixon products -/

lemma rq_succ' {q : K} (hq : NotRootOfUnity q) (t : ℕ) :
    rq q ((t : ℤ) + 1) = rq q t / (1 - q ^ (t + 1)) := by
  rw [← rq_succ hq t]
  have := one_sub_pow_ne_zero hq (n := t + 1) (by omega)
  field_simp

lemma Fd_succ {q : K} (hq : NotRootOfUnity q) (a b c j : ℕ) :
    Fd q a b c ((j : ℤ) + 1) = Fd q a b c j *
      ((1 - q ^ ((a : ℤ) - j)) * (1 - q ^ ((b : ℤ) - j)) * (1 - q ^ ((c : ℤ) - j))) /
      ((1 - q ^ (a + j + 1)) * (1 - q ^ (b + j + 1)) * (1 - q ^ (c + j + 1))) := by
  rw [Fd_eq, Fd_eq]
  have s : ∀ L : ℕ, rq q ((L : ℤ) + ((j : ℤ) + 1)) = rq q ((L : ℤ) + j) / (1 - q ^ (L + j + 1)) := by
    intro L
    rw [show (L : ℤ) + ((j : ℤ) + 1) = ((L + j : ℕ) : ℤ) + 1 by push_cast; ring, rq_succ' hq]
    push_cast; ring_nf
  have p : ∀ L : ℕ, rq q ((L : ℤ) - ((j : ℤ) + 1)) = rq q ((L : ℤ) - j) * (1 - q ^ ((L : ℤ) - j)) := by
    intro L
    rw [show (L : ℤ) - ((j : ℤ) + 1) = ((L : ℤ) - j) - 1 by ring, rq_pred hq]
  rw [s a, s b, s c, p a, p b, p c]
  simp only [div_eq_mul_inv, mul_inv]
  ring_nf

/-- The core term-by-term identity: the `i`-th term of the inner sum is the first term times
the `i`-th term of Jackson's series (apart from the common factor `Wf`). -/
lemma core {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (m a' b' c' i : ℕ) :
    pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) / q ^ (m * i)
      = pw q m * Fd q (m + a') (m + b') (m + c') m *
        (qPoch (q ^ a')⁻¹ q i * qPoch (q ^ b')⁻¹ q i * qPoch (q ^ c')⁻¹ q i) /
        (qPoch (q ^ (a' + 2 * m + 1)) q i * qPoch (q ^ (b' + 2 * m + 1)) q i *
          qPoch (q ^ (c' + 2 * m + 1)) q i) * (q ^ (a' + b' + c' + 2 * m + 1)) ^ i := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  induction i with
  | zero => simp
  | succ i ih =>
    have e : ((m + (i + 1) : ℕ) : ℤ) = ((m + i : ℕ) : ℤ) + 1 := by push_cast; ring
    rw [e, pw_succ q hq0, Fd_succ hq]
    have z : ∀ L : ℕ, q ^ (((m + L : ℕ) : ℤ) - ((m + i : ℕ) : ℤ)) = q ^ L / q ^ i := by
      intro L
      rw [show (((m + L : ℕ) : ℤ) - ((m + i : ℕ) : ℤ)) = (L : ℤ) - (i : ℤ) by push_cast; ring,
        zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
    rw [z a', z b', z c']
    have ih' : pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) =
        q ^ (m * i) * (pw q m * Fd q (m + a') (m + b') (m + c') m *
        (qPoch (q ^ a')⁻¹ q i * qPoch (q ^ b')⁻¹ q i * qPoch (q ^ c')⁻¹ q i) /
        (qPoch (q ^ (a' + 2 * m + 1)) q i * qPoch (q ^ (b' + 2 * m + 1)) q i *
          qPoch (q ^ (c' + 2 * m + 1)) q i) * (q ^ (a' + b' + c' + 2 * m + 1)) ^ i) := by
      rw [← ih]; field_simp
    simp only [qPoch_succ]
    have d1 := one_sub_pow_ne_zero hq (n := m + a' + (m + i) + 1) (by omega)
    have d2 := one_sub_pow_ne_zero hq (n := m + b' + (m + i) + 1) (by omega)
    have d3 := one_sub_pow_ne_zero hq (n := m + c' + (m + i) + 1) (by omega)
    have n1 : qPoch (q ^ (a' + 2 * m + 1)) q i ≠ 0 := by
      rw [qPoch_pow hq]; exact div_ne_zero (qfac_ne_zero hq _) (qfac_ne_zero hq _)
    have n2 : qPoch (q ^ (b' + 2 * m + 1)) q i ≠ 0 := by
      rw [qPoch_pow hq]; exact div_ne_zero (qfac_ne_zero hq _) (qfac_ne_zero hq _)
    have n3 : qPoch (q ^ (c' + 2 * m + 1)) q i ≠ 0 := by
      rw [qPoch_pow hq]; exact div_ne_zero (qfac_ne_zero hq _) (qfac_ne_zero hq _)
    have f1 : 1 - q ^ (a' + 2 * m + 1) * q ^ i ≠ 0 := by
      rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
    have f2 : 1 - q ^ (b' + 2 * m + 1) * q ^ i ≠ 0 := by
      rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
    have f3 : 1 - q ^ (c' + 2 * m + 1) * q ^ i ≠ 0 := by
      rw [← pow_add]; exact one_sub_pow_ne_zero hq (by omega)
    calc -q ^ (3 * (m + i) + 1) * pw q ((m + i : ℕ) : ℤ) *
          (Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) *
            ((1 - q ^ a' / q ^ i) * (1 - q ^ b' / q ^ i) * (1 - q ^ c' / q ^ i)) /
            ((1 - q ^ (m + a' + (m + i) + 1)) * (1 - q ^ (m + b' + (m + i) + 1)) *
              (1 - q ^ (m + c' + (m + i) + 1)))) / q ^ (m * (i + 1))
        = (pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ)) *
            (-q ^ (3 * (m + i) + 1) *
            ((1 - q ^ a' / q ^ i) * (1 - q ^ b' / q ^ i) * (1 - q ^ c' / q ^ i)) /
            ((1 - q ^ (m + a' + (m + i) + 1)) * (1 - q ^ (m + b' + (m + i) + 1)) *
              (1 - q ^ (m + c' + (m + i) + 1))) / q ^ (m * (i + 1))) := by ring
      _ = _ := by
        rw [ih']
        field_simp
        ring

/-! ### The inner sums -/

/-- Connection coefficients extended to `n = 0`: `e_0 = 1 = φ_0`. -/
noncomputable def Bt (q : K) (n m : ℕ) : K := if n = 0 then (if m = 0 then 1 else 0) else Bc q n m

/-- The `m`-th inner sum. -/
noncomputable def Um (q : K) (R a b c m : ℕ) : K :=
  ∑ n ∈ range (R + 1), pw q n * Fd q a b c n * Bt q n m

lemma qPoch_inv_pow_zero {q : K} (hq0 : q ≠ 0) (N i : ℕ) (h : N < i) :
    qPoch (q ^ N)⁻¹ q i = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, i = N + 1 + t := ⟨i - N - 1, by omega⟩
  induction t with
  | zero =>
    rw [Nat.add_zero, qPoch_succ]
    have : (q ^ N)⁻¹ * q ^ N = 1 := inv_mul_cancel₀ (pow_ne_zero _ hq0)
    rw [this]; ring
  | succ t ih => rw [← Nat.add_assoc, qPoch_succ, ih (by omega)]; ring

lemma qPoch_pow_ne_zero {q : K} (hq : NotRootOfUnity q) (s n : ℕ) : qPoch (q ^ (s + 1)) q n ≠ 0 := by
  rw [qPoch_pow hq]; exact div_ne_zero (qfac_ne_zero hq _) (qfac_ne_zero hq _)

/-- Evaluation of the inner sums by Jackson's summation. -/
theorem Um_eval {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q)
    (a b c m : ℕ) (hm : m ≤ min a (min b c)) :
    Um q (a + b + c + 1) a b c m = q ^ (m ^ 2) * (qfac q (a + b + c - m) /
      (qfac q (2 * m) * qfac q (a - m) * qfac q (b - m) * qfac q (c - m))) := by
  have hqk : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  obtain ⟨a', rfl⟩ : ∃ a', a = m + a' := ⟨a - m, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = m + b' := ⟨b - m, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = m + c' := ⟨c - m, by omega⟩
  set R := (m + a') + (m + b') + (m + c') + 1 with hR
  -- Step 1: drop the vanishing terms n < m and reindex n = m + i
  have step1 : Um q R (m + a') (m + b') (m + c') m = ∑ i ∈ range (R + 1 - m),
      pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) * Bt q (m + i) m := by
    unfold Um
    rw [show R + 1 = m + (R + 1 - m) by omega, Finset.sum_range_add]
    have : ∑ n ∈ range m, pw q n * Fd q (m + a') (m + b') (m + c') n * Bt q n m = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' : n < m := Finset.mem_range.mp hn
      have : Bt q n m = 0 := by
        unfold Bt
        split_ifs with h0 h1
        · omega
        · rfl
        · exact Bc_eq_zero hq0 hn'
      rw [this, mul_zero]
    rw [this, zero_add, show m + (R + 1 - m) - m = R + 1 - m by omega]
  -- Step 2: shifted connection coefficients
  have step2 : ∀ i, Bt q (m + i) m =
      (if m = 0 then 1 else Bc q m m) * Wf q (q ^ (2 * m)) i / q ^ (m * i) := by
    intro i
    by_cases h0 : m = 0
    · subst h0
      simp only [Bt, zero_add, Nat.zero_mul, pow_zero, mul_zero, div_one]
      by_cases hi : i = 0
      · subst hi; simp [Wf]
      · rw [if_neg hi, Bc_shift0 hq i (by omega)]; simp
    · rw [if_neg h0]
      simp only [Bt, if_neg (show m + i ≠ 0 by omega)]
      exact Bc_shift hq hq0 m i (by omega)
  have hlead : pw q m * (if m = 0 then 1 else Bc q m m) = q ^ (m * m) := by
    by_cases h0 : m = 0
    · subst h0; simp [pw_zero]
    · rw [if_neg h0]; exact pw_Bmm hq hq0 m (by omega)
  -- Step 3: the term-by-term identity
  set α := q ^ (2 * m) with hα
  set β := (q ^ a')⁻¹ with hβ
  set γ := (q ^ b')⁻¹ with hγ
  have hαβ : α * q / β = q ^ (a' + 2 * m + 1) := by rw [hα, hβ]; field_simp; ring
  have hαγ : α * q / γ = q ^ (b' + 2 * m + 1) := by rw [hα, hγ]; field_simp; ring
  have hαN : α * q ^ (c' + 1) = q ^ (c' + 2 * m + 1) := by rw [hα]; ring
  have harg : α * q ^ (c' + 1) / (β * γ) = q ^ (a' + b' + c' + 2 * m + 1) := by
    rw [hα, hβ, hγ]; field_simp; ring
  set J : ℕ → K := fun i => Wf q α i * (qPoch β q i * qPoch γ q i * qPoch (q ^ c')⁻¹ q i) /
        (qPoch (α * q / β) q i * qPoch (α * q / γ) q i * qPoch (α * q ^ (c' + 1)) q i) *
        (α * q ^ (c' + 1) / (β * γ)) ^ i with hJdef
  have step3 : ∀ i, pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ)
      * Bt q (m + i) m = q ^ (m * m) * Fd q (m + a') (m + b') (m + c') m * J i := by
    intro i
    rw [step2 i, hJdef]
    simp only []
    rw [harg, hαβ, hαγ, hαN, hβ, hγ]
    have hc := core hq hq0 m a' b' c' i
    calc pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) *
          ((if m = 0 then 1 else Bc q m m) * Wf q α i / q ^ (m * i))
        = (pw q ((m + i : ℕ) : ℤ) * Fd q (m + a') (m + b') (m + c') ((m + i : ℕ) : ℤ) / q ^ (m * i))
          * ((if m = 0 then 1 else Bc q m m) * Wf q α i) := by ring
      _ = _ := by
        rw [hc, ← hlead]
        ring
  rw [step1, Finset.sum_congr rfl fun i _ => step3 i, ← Finset.mul_sum]
  -- Step 4: truncate at N = c' and apply Jackson
  have trunc : ∑ i ∈ range (R + 1 - m), J i = ∑ i ∈ range (c' + 1), J i := by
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
  -- Step 5: simplify Jackson's right-hand side
  have hαq : α * q = q ^ (2 * m + 1) := by rw [hα]; ring
  have hαβγ : α * q / (β * γ) = q ^ (a' + b' + 2 * m + 1) := by rw [hα, hβ, hγ]; field_simp; ring
  rw [hαβγ, hαβ, hαγ, hαq, qPoch_pow hq, qPoch_pow hq, qPoch_pow hq, qPoch_pow hq]
  rw [Fd, show ((m + a' : ℕ) : ℤ) + (m : ℤ) = ((m + a' + m : ℕ) : ℤ) by push_cast; ring,
    show ((m + b' : ℕ) : ℤ) + (m : ℤ) = ((m + b' + m : ℕ) : ℤ) by push_cast; ring,
    show ((m + c' : ℕ) : ℤ) + (m : ℤ) = ((m + c' + m : ℕ) : ℤ) by push_cast; ring,
    qbinZ_of_nat (n := m + a' + (m + b')) (k := m + a' + m) (by omega),
    qbinZ_of_nat (n := m + b' + (m + c')) (k := m + b' + m) (by omega),
    qbinZ_of_nat (n := m + c' + (m + a')) (k := m + c' + m) (by omega)]
  · rw [show m + a' + (m + b') - (m + a' + m) = b' by omega,
      show m + b' + (m + c') - (m + b' + m) = c' by omega,
      show m + c' + (m + a') - (m + c' + m) = a' by omega,
      show m + a' + (m + b') + (m + c') - m = a' + b' + c' + 2 * m by omega,
      show m + a' - m = a' by omega, show m + b' - m = b' by omega, show m + c' - m = c' by omega,
      show m + a' + (m + b') = a' + b' + 2 * m by ring, show m + b' + (m + c') = b' + c' + 2 * m by ring,
      show m + c' + (m + a') = a' + c' + 2 * m by ring, show m + a' + m = a' + 2 * m by ring,
      show m + b' + m = b' + 2 * m by ring, show m + c' + m = c' + 2 * m by ring,
      show 2 * m + c' = c' + 2 * m by ring, show a' + b' + 2 * m + c' = a' + b' + c' + 2 * m by ring,
      show a' + 2 * m + c' = a' + c' + 2 * m by ring]
    have hf := qfac_ne_zero hq
    field_simp [hf]
    ring

/-! ### Assembly -/

lemma Fd_zero_of_gt (q : K) (a b c n : ℕ) (h : min a (min b c) < n) : Fd q a b c n = 0 := by
  rw [Fd_eq]
  rcases (show a < n ∨ b < n ∨ c < n by omega) with h | h | h
  · rw [rq_neg (t := (a : ℤ) - n) (by omega)]; ring
  · rw [rq_neg (t := (b : ℤ) - n) (by omega)]; ring
  · rw [rq_neg (t := (c : ℤ) - n) (by omega)]; ring

lemma Bt_zero_of_lt {q : K} (hq0 : q ≠ 0) {n m : ℕ} (h : n < m) : Bt q n m = 0 := by
  unfold Bt
  split_ifs with h0 h1
  · omega
  · rfl
  · exact Bc_eq_zero hq0 h

lemma Um_zero {q : K} (hq0 : q ≠ 0) (R a b c m : ℕ) (h : min a (min b c) < m) :
    Um q R a b c m = 0 := by
  refine Finset.sum_eq_zero fun n _ => ?_
  rcases lt_or_ge n m with hn | hn
  · rw [Bt_zero_of_lt hq0 hn, mul_zero]
  · rw [Fd_zero_of_gt q a b c n (by omega)]; ring

lemma Icc_succ_eq (R : ℕ) :
    Icc (-((R + 1 : ℕ) : ℤ)) ((R + 1 : ℕ) : ℤ) =
      insert (-((R : ℤ) + 1)) (insert ((R : ℤ) + 1) (Icc (-(R : ℤ)) R)) := by
  ext j; simp only [mem_Icc, mem_insert]; omega

lemma sum_Icc_split (f : ℤ → K) (R : ℕ) :
    ∑ j ∈ Icc (-(R : ℤ)) R, f j = f 0 + ∑ i ∈ range R, (f ((i : ℤ) + 1) + f (-((i : ℤ) + 1))) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Icc_succ_eq, Finset.sum_insert (by simp <;> omega), Finset.sum_insert (by simp <;> omega), ih,
      Finset.sum_range_succ]
    try ring

/-- Pairing `j` with `-j`. -/
lemma dixonSum_pair {q z : K} (hq0 : q ≠ 0) (hz : z ≠ 0) (R a b c : ℕ) :
    dixonSum q z R a b c 0 0 0 = Fd q a b c 0 +
      ∑ i ∈ range R, pw q ((i + 1 : ℕ) : ℤ) * Fd q a b c ((i + 1 : ℕ) : ℤ) *
        (z ^ (i + 1) + (q / z) ^ (i + 1)) := by
  have h1 : dixonSum q z R a b c 0 0 0 = ∑ j ∈ Icc (-(R : ℤ)) R, pw q j * z ^ j * Fd q a b c j := by
    unfold dixonSum Fd
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_zero]; ring
  rw [h1, sum_Icc_split]
  simp only [pw_zero, zpow_zero, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, Fd_neg, pw_neg_nat q hq0, zpow_neg, zpow_natCast, div_pow]
  field_simp

/-- `e_n = ∑_m Bt(n,m) φ_m` for `n ≤ R`. -/
lemma e_expand {q z : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hz : z ≠ 0) (R n : ℕ)
    (hn1 : 1 ≤ n) (hn : n ≤ R) :
    z ^ n + (q / z) ^ n = ∑ m ∈ range (R + 1), Bt q n m * phi q z m := by
  rw [lemma1 hq hq0 hz n hn1]
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    simp only [Bt, if_neg (show n ≠ 0 by omega), Bc_eq_zero hq0 (show n < m by omega), zero_mul]
  · intro m _; simp only [Bt, if_neg (show n ≠ 0 by omega)]; rfl

/-- The sum equals `∑_m U_m φ_m`. -/
lemma dixonSum_eq_Um {q z : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hz : z ≠ 0) (R a b c : ℕ) :
    dixonSum q z R a b c 0 0 0 = ∑ m ∈ range (R + 1), Um q R a b c m * phi q z m := by
  unfold Um
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_range_succ', dixonSum_pair hq0 hz, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [e_expand hq hq0 hz R (i + 1) (by omega) (by simp at hi; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · rw [Finset.sum_eq_single 0]
    · simp [Bt, phi, pw_zero]
    · intro m _ hm; simp [Bt, hm]
    · intro h; simp at h

/-- **Theorem A follows from Jackson's summation.** -/
theorem thmA_of_jackson {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q) :
    ThmA q := by
  intro z hz a b c
  rw [dixonSum_eq_Um hq hq0 hz, rhsA]
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro m hm; simp only [Finset.mem_range] at hm ⊢; omega
  · intro m hm
    simp only [Finset.mem_sdiff, Finset.mem_range, not_lt] at hm
    rw [Um_zero hq0 _ a b c m (by omega), zero_mul]
  · intro m hm
    simp only [Finset.mem_range] at hm
    rw [Um_eval hq hq0 hJ a b c m (by omega)]

end QPent
