import QPentagonal.Basic

/-!
# Lemma 1: expansion of `z^j + (q/z)^j` in the basis `φ_m(z) = (z;q)_m (q/z;q)_m`

For `j ≥ 1`,
  `z^j + (q/z)^j = ∑_{m=0}^{j} B(j,m) φ_m(z)`
with `B(j,0) = 1 + q^j` and, for `m ≥ 1`,
  `B(j,m) = C_m q^{-mj} (1 - q^{2j}) ∏_{i=j-m+1}^{j+m-1} (1 - q^i)`,
  `C_m = (-1)^m q^{binom(m,2)+m} / (q;q)_{2m}`.
The product is written as `(q^{j-m+1}; q)_{2m-1}`; it vanishes automatically for `m > j`.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- `φ_m(z) = (z;q)_m (q/z;q)_m`. -/
def phiC (q z : K) (m : ℕ) : K := qPoch z q m * qPoch (q / z) q m

/-- `C_m`, defined by `C_0 = 1`, `C_{m+1} = C_m · (-q^{m+1}) / ((1-q^{2m+1})(1-q^{2m+2}))`. -/
def Cm (q : K) : ℕ → K
  | 0 => 1
  | m + 1 => Cm q m * (-q ^ (m + 1)) / ((1 - q ^ (2 * m + 1)) * (1 - q ^ (2 * m + 2)))

/-- The connection coefficient `B(j,m)`. -/
noncomputable def Bc (q : K) (j m : ℕ) : K :=
  if m = 0 then 1 + q ^ j
  else Cm q m * (1 - q ^ (2 * j)) * qPoch (q ^ j * q / q ^ m) q (2 * m - 1) / q ^ (j * m)

lemma qPoch_succ' (x q : K) (n : ℕ) : qPoch x q (n + 1) = (1 - x) * qPoch (x * q) q n := by
  induction n with
  | zero => simp [qPoch_succ]
  | succ n ih =>
    rw [qPoch_succ, ih, qPoch_succ]; ring

lemma phiC_succ (q z : K) (m : ℕ) :
    phiC q z (m + 1) = phiC q z m * ((1 - z * q ^ m) * (1 - q / z * q ^ m)) := by
  simp only [phiC, qPoch_succ]; ring

/-- `(z + q/z) φ_m = q^{-m} ((1 + q^{2m+1}) φ_m - φ_{m+1})`. -/
lemma w_phiC {q z : K} (hq0 : q ≠ 0) (hz : z ≠ 0) (m : ℕ) :
    (z + q / z) * phiC q z m = ((1 + q ^ (2 * m + 1)) * phiC q z m - phiC q z (m + 1)) / q ^ m := by
  rw [phiC_succ]
  have : q ^ m ≠ 0 := pow_ne_zero _ hq0
  field_simp
  ring

/-- The three-term recurrence of the connection coefficients (valid for all `m`). -/
lemma Bc_rec {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (n m : ℕ) :
    Bc q (n + 2) (m + 1) = (1 + q ^ (2 * m + 3)) * Bc q (n + 1) (m + 1) / q ^ (m + 1)
      - Bc q (n + 1) m / q ^ m - q * Bc q n (m + 1) := by
  have hqm : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  rcases m with _ | m
  · -- m + 1 = 1
    have h1 := one_sub_pow_ne_zero hq (n := 1) le_rfl
    have h2 := one_sub_pow_ne_zero hq (n := 2) (by norm_num)
    simp only [pow_one] at h1
    simp only [Bc, Cm, if_neg (Nat.succ_ne_zero 0)]
    norm_num [qPoch_succ]
    field_simp
    ring
  · -- m + 2 ≥ 2
    simp only [Bc, if_neg (Nat.succ_ne_zero _)]
    have e1 : 2 * (m + 1 + 1) - 1 = 2 * m + 2 + 1 := by omega
    have e2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e1, e2]
    set x := q ^ (n + 1) * q / q ^ (m + 1 + 1) with hx
    have hx1 : q ^ (n + 2) * q / q ^ (m + 1 + 1) = x * q := by
      rw [hx]; field_simp; ring
    have hx3 : q ^ (n + 1) * q / q ^ (m + 1) = x * q := by
      rw [hx]; field_simp; ring
    have hx4 : q ^ n * q / q ^ (m + 1 + 1) * q = x := by
      rw [hx]; field_simp; ring
    rw [hx1, hx3]
    set X := qPoch (x * q) q (2 * m + 1) with hX
    have p1 : qPoch (x * q) q (2 * m + 2 + 1) =
        X * (1 - x * q * q ^ (2 * m + 1)) * (1 - x * q * q ^ (2 * m + 2)) := by
      rw [qPoch_succ, qPoch_succ]
    have p2 : qPoch x q (2 * m + 2 + 1) = (1 - x) * X * (1 - x * q * q ^ (2 * m + 1)) := by
      rw [qPoch_succ', qPoch_succ, hX]; ring
    have p4 : qPoch (q ^ n * q / q ^ (m + 1 + 1)) q (2 * m + 2 + 1) =
        (1 - q ^ n * q / q ^ (m + 1 + 1)) * (1 - x) * X := by
      rw [qPoch_succ', hx4, qPoch_succ', hX]; ring
    rw [p1, p2, p4]
    have c2 : Cm q (m + 1 + 1) = Cm q (m + 1) * (-q ^ (m + 1 + 1)) /
        ((1 - q ^ (2 * (m + 1) + 1)) * (1 - q ^ (2 * (m + 1) + 2))) := rfl
    rw [c2]
    have h1 := one_sub_pow_ne_zero hq (n := 2 * (m + 1) + 1) (by omega)
    have h2 := one_sub_pow_ne_zero hq (n := 2 * (m + 1) + 2) (by omega)
    rw [hx]
    field_simp
    simp only [← pow_mul]
    ring

/-- The connection coefficients vanish for `m > j`. -/
lemma Bc_eq_zero {q : K} (hq0 : q ≠ 0) {j m : ℕ} (h : j < m) : Bc q j m = 0 := by
  have hqm : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  have hm : m ≠ 0 := by omega
  simp only [Bc, if_neg hm]
  have : qPoch (q ^ j * q / q ^ m) q (2 * m - 1) = 0 := by
    obtain ⟨t, ht⟩ : ∃ t, 2 * m - 1 = (m - j - 1) + 1 + t := ⟨2 * m - 1 - (m - j), by omega⟩
    rw [ht]
    have key : ∀ s : ℕ, qPoch (q ^ j * q / q ^ m) q (m - j - 1 + 1 + s) = 0 := by
      intro s
      induction s with
      | zero =>
        rw [Nat.add_zero, qPoch_succ]
        have : q ^ j * q / q ^ m * q ^ (m - j - 1) = 1 := by
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq (hqm m), ← pow_succ, ← pow_add]
          congr 1; omega
        rw [this]; ring
      | succ s ih => rw [← Nat.add_assoc, qPoch_succ, ih]; ring
    exact key t
  rw [this]; ring

/-- **Lemma 1.** -/
theorem lemma1 {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → z ^ j + (q / z) ^ j = ∑ m ∈ range (j + 1), Bc q j m * phiC q z m := by
  have hqm : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  -- two-step induction
  suffices H : ∀ n : ℕ, (z ^ (n + 1) + (q / z) ^ (n + 1) =
      ∑ m ∈ range (n + 2), Bc q (n + 1) m * phiC q z m) ∧
      (z ^ (n + 2) + (q / z) ^ (n + 2) = ∑ m ∈ range (n + 3), Bc q (n + 2) m * phiC q z m) by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact (H n).1
  intro n
  induction n with
  | zero =>
    have h1 := one_sub_pow_ne_zero hq (n := 1) le_rfl
    have h2 := one_sub_pow_ne_zero hq (n := 2) (by norm_num)
    have h3 := one_sub_pow_ne_zero hq (n := 3) (by norm_num)
    have h4 := one_sub_pow_ne_zero hq (n := 4) (by norm_num)
    simp only [pow_one] at h1
    constructor
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bc, Cm, phiC]
      norm_num [qPoch_succ]
      field_simp
      ring
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Bc, Cm, phiC]
      norm_num [qPoch_succ]
      field_simp
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨ih1, ih2⟩ := ih
    show z ^ (n + 3) + (q / z) ^ (n + 3) = ∑ m ∈ range (n + 4), Bc q (n + 3) m * phiC q z m
    have hrec3 : z ^ (n + 3) + (q / z) ^ (n + 3) =
        (z + q / z) * (z ^ (n + 2) + (q / z) ^ (n + 2)) - q * (z ^ (n + 1) + (q / z) ^ (n + 1)) := by
      have key : ∀ y : K, z ^ (n + 3) + y ^ (n + 3) =
          (z + y) * (z ^ (n + 2) + y ^ (n + 2)) - (z * y) * (z ^ (n + 1) + y ^ (n + 1)) := by
        intro y; ring
      have hzy : z * (q / z) = q := by field_simp
      have := key (q / z); rw [hzy] at this; exact this
    rw [hrec3, ih2, ih1]
    set B3 := Bc q (n + 3) with hB3
    set B2 := Bc q (n + 2) with hB2
    set B1 := Bc q (n + 1) with hB1
    set φ := phiC q z with hφ
    have hrec : ∀ m, B3 (m + 1) = (1 + q ^ (2 * m + 3)) * B2 (m + 1) / q ^ (m + 1)
        - B2 m / q ^ m - q * B1 (m + 1) := fun m => Bc_rec hq hq0 (n + 1) m
    have z1 : B2 (n + 3) = 0 := Bc_eq_zero hq0 (by omega)
    have z2 : B1 (n + 3) = 0 := Bc_eq_zero hq0 (by omega)
    have z3 : B1 (n + 2) = 0 := Bc_eq_zero hq0 (by omega)
    have b0 : B3 0 = (1 + q) * B2 0 - q * B1 0 := by
      simp [hB3, hB2, hB1, Bc]; ring
    set SA := ∑ m ∈ range (n + 3), (1 + q ^ (2 * m + 3)) * B2 (m + 1) / q ^ (m + 1) * φ (m + 1)
    set SB := ∑ m ∈ range (n + 3), B2 m / q ^ m * φ (m + 1)
    set SC := ∑ m ∈ range (n + 3), q * B1 (m + 1) * φ (m + 1)
    have hL : ∑ m ∈ range (n + 4), B3 m * φ m = SA - SB - SC + B3 0 * φ 0 := by
      rw [Finset.sum_range_succ']
      congr 1
      simp only [hrec, sub_mul, Finset.sum_sub_distrib]
      rfl
    have hW : (z + q / z) * ∑ m ∈ range (n + 3), B2 m * φ m =
        ∑ m ∈ range (n + 3), (1 + q ^ (2 * m + 1)) * B2 m / q ^ m * φ m - SB := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_left_comm, hφ, w_phiC hq0 hz]; ring
    have hA : ∑ m ∈ range (n + 3), (1 + q ^ (2 * m + 1)) * B2 m / q ^ m * φ m
        = (1 + q) * B2 0 * φ 0 + SA := by
      have hSA : SA = ∑ m ∈ range (n + 2),
          (1 + q ^ (2 * m + 3)) * B2 (m + 1) / q ^ (m + 1) * φ (m + 1) := by
        simp only [SA]; rw [Finset.sum_range_succ, z1]; simp
      rw [Finset.sum_range_succ', hSA, add_comm]
      congr 1
      simp
    have hC : q * ∑ m ∈ range (n + 2), B1 m * φ m = q * B1 0 * φ 0 + SC := by
      rw [Finset.sum_range_succ', mul_add]
      have : SC = q * ∑ m ∈ range (n + 1), B1 (m + 1) * φ (m + 1) := by
        simp only [SC]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, z2, z3, Finset.mul_sum]
        simp only [mul_zero, zero_mul, add_zero]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [this]; ring
    rw [hL, hW, hA, hC, b0]
    ring
end QPent
