import QPentagonal.Auxiliary

/-!
# Lemma 2: expansion of `h_j(t) = ∑_{|i|<j} t^i` in the basis `ψ_m(t) = (qt;q)_m (q/t;q)_m`

For `j ≥ 1`,
  `h_j(t) = ∑_{m<j} B'(j,m) ψ_m(t)`,
  `B'(j,m) = (-1)^m q^{binom(m+1,2) - (m+1)(j-1)} (1 - q^{2j-1}) (q^{j-m};q)_{2m} / (q;q)_{2m+1}`.
The constant `(-1)^m q^{binom(m+1,2)} / (q;q)_{2m+1}` is `Dm q m`, defined recursively.
-/

open Finset

namespace QPent

variable {K : Type*} [Field K]

/-- `ψ_m(t) = (qt;q)_m (q/t;q)_m`. -/
def psiC (q t : K) (m : ℕ) : K := qPoch (q * t) q m * qPoch (q / t) q m

/-- `h_j(t) = ∑_{|i|<j} t^i`, written as `t^{-(j-1)} ∑_{i<2j-1} t^i`. -/
noncomputable def hS (t : K) (j : ℕ) : K := (∑ i ∈ range (2 * j - 1), t ^ i) / t ^ (j - 1)

/-- `D_m = (-1)^m q^{binom(m+1,2)} / (q;q)_{2m+1}`. -/
noncomputable def Dm (q : K) : ℕ → K
  | 0 => (1 - q)⁻¹
  | m + 1 => Dm q m * (-q ^ (m + 1)) / ((1 - q ^ (2 * m + 2)) * (1 - q ^ (2 * m + 3)))

/-- The connection coefficient `B'(j,m)`. -/
noncomputable def Bp (q : K) (j m : ℕ) : K :=
  Dm q m * (1 - q ^ (2 * j) / q) * qPoch (q ^ j / q ^ m) q (2 * m) * q ^ (m + 1) / q ^ ((m + 1) * j)

lemma psiC_succ (q t : K) (m : ℕ) :
    psiC q t (m + 1) = psiC q t m * ((1 - q * t * q ^ m) * (1 - q / t * q ^ m)) := by
  simp only [psiC, qPoch_succ]; ring

/-- `(t + 1/t) ψ_m = q^{-(m+1)} ((1 + q^{2m+2}) ψ_m - ψ_{m+1})`. -/
lemma u_psiC {q t : K} (hq0 : q ≠ 0) (ht : t ≠ 0) (m : ℕ) :
    (t + 1 / t) * psiC q t m =
      ((1 + q ^ (2 * m + 2)) * psiC q t m - psiC q t (m + 1)) / q ^ (m + 1) := by
  rw [psiC_succ]
  have : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  field_simp
  ring

lemma hS_rec {t : K} (ht : t ≠ 0) (n : ℕ) :
    hS t (n + 3) = (t + 1 / t) * hS t (n + 2) - hS t (n + 1) := by
  unfold hS
  rw [show 2 * (n + 3) - 1 = 2 * n + 1 + 2 + 2 by omega, show 2 * (n + 2) - 1 = 2 * n + 1 + 2 by omega,
    show 2 * (n + 1) - 1 = 2 * n + 1 by omega, show n + 3 - 1 = n + 2 by omega,
    show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
  simp only [Finset.sum_range_succ]
  set G := ∑ i ∈ range (2 * n + 1), t ^ i
  field_simp
  ring

lemma Bp_rec {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (n m : ℕ) :
    Bp q (n + 3) (m + 1) = (1 + q ^ (2 * m + 4)) * Bp q (n + 2) (m + 1) / q ^ (m + 2)
      - Bp q (n + 2) m / q ^ (m + 1) - Bp q (n + 1) (m + 1) := by
  have hqm : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  simp only [Bp]
  set x := q ^ (n + 1) / q ^ (m + 1) with hx
  have hx1 : q ^ (n + 3) / q ^ (m + 1) = x * q * q := by rw [hx]; field_simp; ring
  have hx2 : q ^ (n + 2) / q ^ (m + 1) = x * q := by rw [hx]; field_simp; ring
  have hx3 : q ^ (n + 2) / q ^ m = x * q * q := by rw [hx]; field_simp; ring
  rw [hx1, hx2, hx3]
  set X := qPoch (x * q * q) q (2 * m) with hX
  have p1 : qPoch (x * q * q) q (2 * (m + 1)) =
      X * (1 - x * q * q * q ^ (2 * m)) * (1 - x * q * q * q ^ (2 * m + 1)) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qPoch_succ, qPoch_succ]
  have p2 : qPoch (x * q) q (2 * (m + 1)) = (1 - x * q) * X * (1 - x * q * q * q ^ (2 * m)) := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qPoch_succ', qPoch_succ, hX]; ring
  have p4 : qPoch x q (2 * (m + 1)) = (1 - x) * (1 - x * q) * X := by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, qPoch_succ', qPoch_succ', hX]; ring
  rw [p1, p2, p4]
  have c2 : Dm q (m + 1) = Dm q m * (-q ^ (m + 1)) /
      ((1 - q ^ (2 * m + 2)) * (1 - q ^ (2 * m + 3))) := rfl
  rw [c2]
  have h1 := one_sub_pow_ne_zero hq (n := 2 * m + 2) (by omega)
  have h2 := one_sub_pow_ne_zero hq (n := 2 * m + 3) (by omega)
  rw [hx]
  field_simp
  try simp only [← pow_mul]
  ring

lemma Bp_rec0 {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (n : ℕ) :
    Bp q (n + 3) 0 = (1 + q ^ 2) * Bp q (n + 2) 0 / q - Bp q (n + 1) 0 := by
  have h1 := one_sub_pow_ne_zero hq (n := 1) le_rfl
  simp only [pow_one] at h1
  simp only [Bp, Dm, qPoch, zero_add, one_mul, mul_one]
  field_simp
  ring

/-- `B'(j,m) = 0` for `1 ≤ j ≤ m`. -/
lemma Bp_eq_zero {q : K} (hq0 : q ≠ 0) {j m : ℕ} (hj : 1 ≤ j) (h : j ≤ m) : Bp q j m = 0 := by
  have hqm : ∀ k : ℕ, q ^ k ≠ 0 := fun k => pow_ne_zero _ hq0
  simp only [Bp]
  have : qPoch (q ^ j / q ^ m) q (2 * m) = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, 2 * m = (m - j) + 1 + s := ⟨m + j - 1, by omega⟩
    rw [hs]
    have key : ∀ s : ℕ, qPoch (q ^ j / q ^ m) q (m - j + 1 + s) = 0 := by
      intro s
      induction s with
      | zero =>
        rw [Nat.add_zero, qPoch_succ]
        have : q ^ j / q ^ m * q ^ (m - j) = 1 := by
          rw [div_mul_eq_mul_div, div_eq_one_iff_eq (hqm m), ← pow_add]
          congr 1; omega
        rw [this]; ring
      | succ s ih => rw [← Nat.add_assoc, qPoch_succ, ih]; ring
    exact key s
  rw [this]; ring

/-- **Lemma 2.** -/
theorem lemma2 {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {t : K} (ht : t ≠ 0) :
    ∀ j : ℕ, 1 ≤ j → hS t j = ∑ m ∈ range j, Bp q j m * psiC q t m := by
  suffices H : ∀ n : ℕ, (hS t (n + 1) = ∑ m ∈ range (n + 1), Bp q (n + 1) m * psiC q t m) ∧
      (hS t (n + 2) = ∑ m ∈ range (n + 2), Bp q (n + 2) m * psiC q t m) by
    intro j hj
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact (H n).1
  intro n
  induction n with
  | zero =>
    have h1 := one_sub_pow_ne_zero hq (n := 1) le_rfl
    have h2 := one_sub_pow_ne_zero hq (n := 2) (by norm_num)
    have h3 := one_sub_pow_ne_zero hq (n := 3) (by norm_num)
    simp only [pow_one] at h1
    constructor
    · simp only [hS, Finset.sum_range_succ, Finset.sum_range_zero, Bp, Dm, psiC]
      norm_num [qPoch_succ]
      field_simp
    · simp only [hS, Finset.sum_range_succ, Finset.sum_range_zero, Bp, Dm, psiC]
      norm_num [qPoch_succ]
      field_simp
      ring
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨ih1, ih2⟩ := ih
    show hS t (n + 3) = ∑ m ∈ range (n + 3), Bp q (n + 3) m * psiC q t m
    rw [hS_rec ht, ih2, ih1]
    set B3 := Bp q (n + 3) with hB3
    set B2 := Bp q (n + 2) with hB2
    set B1 := Bp q (n + 1) with hB1
    set ψ := psiC q t with hψ
    have hrec : ∀ m, B3 (m + 1) = (1 + q ^ (2 * m + 4)) * B2 (m + 1) / q ^ (m + 2)
        - B2 m / q ^ (m + 1) - B1 (m + 1) := fun m => Bp_rec hq hq0 n m
    have z1 : B2 (n + 2) = 0 := Bp_eq_zero hq0 (by omega) le_rfl
    have z2 : B1 (n + 2) = 0 := Bp_eq_zero hq0 (by omega) (by omega)
    have z3 : B1 (n + 1) = 0 := Bp_eq_zero hq0 (by omega) le_rfl
    have b0 : B3 0 = (1 + q ^ 2) * B2 0 / q - B1 0 := Bp_rec0 hq hq0 n
    set SA := ∑ m ∈ range (n + 2), (1 + q ^ (2 * m + 4)) * B2 (m + 1) / q ^ (m + 2) * ψ (m + 1)
    set SB := ∑ m ∈ range (n + 2), B2 m / q ^ (m + 1) * ψ (m + 1)
    set SC := ∑ m ∈ range (n + 2), B1 (m + 1) * ψ (m + 1)
    have hL : ∑ m ∈ range (n + 3), B3 m * ψ m = SA - SB - SC + B3 0 * ψ 0 := by
      rw [Finset.sum_range_succ']
      congr 1
      simp only [hrec, sub_mul, Finset.sum_sub_distrib]
      rfl
    have hW : (t + 1 / t) * ∑ m ∈ range (n + 2), B2 m * ψ m =
        ∑ m ∈ range (n + 2), (1 + q ^ (2 * m + 2)) * B2 m / q ^ (m + 1) * ψ m - SB := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_left_comm, hψ, u_psiC hq0 ht]; ring
    have hA : ∑ m ∈ range (n + 2), (1 + q ^ (2 * m + 2)) * B2 m / q ^ (m + 1) * ψ m
        = (1 + q ^ 2) * B2 0 / q * ψ 0 + SA := by
      have hSA : SA = ∑ m ∈ range (n + 1),
          (1 + q ^ (2 * m + 4)) * B2 (m + 1) / q ^ (m + 2) * ψ (m + 1) := by
        simp only [SA]; rw [Finset.sum_range_succ, z1]; simp
      rw [Finset.sum_range_succ', hSA, add_comm]
      have e : ∀ m : ℕ, 2 * (m + 1) + 2 = 2 * m + 4 := fun m => by ring
      simp only [e, mul_zero, zero_add, pow_one]
    have hC : ∑ m ∈ range (n + 1), B1 m * ψ m = B1 0 * ψ 0 + SC := by
      rw [Finset.sum_range_succ', add_comm]
      have : SC = ∑ m ∈ range n, B1 (m + 1) * ψ (m + 1) := by
        simp only [SC]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, z2, z3]
        simp
      rw [this]
    rw [hL, hW, hA, hC, b0]
    ring

end QPent
