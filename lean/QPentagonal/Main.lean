import QPentagonal.TheoremA
import QPentagonal.TheoremB
import QPentagonal.Jackson
import QPentagonal.Instances

/-!
# Main results

* `QPent.thmA_of_jackson` : Theorem A (z-deformed q-Dixon identity) for all `a b c`,
  assuming only Jackson's 6φ5 summation `JacksonSum q`.
* `QPent.thmB_of_jackson` : Theorem B (half-integer centre) for all `a b c`, same assumption.
* `QPent.thmC_i_of_jackson`, `QPent.thmC_ii_of_jackson` : Theorem C (i), (ii) (mixed shifts),
  same assumption.
* `QPent.lemma2` : connection coefficients of `h_j(t) = ∑_{|i|<j} t^i`, unconditional.
* `QPent.reduction_001`, `QPent.reduction_011` : Theorem C reductions, unconditional.
* `QPent.lemma1` : connection coefficients of `z^j + (q/z)^j`, unconditional.
* `QPent.thmA_111`, …, `QPent.thmB_112` : instances of Theorems A and B, unconditional.
-/

namespace QPent

variable {K : Type*} [Field K]

/-- **Theorem A**, unconditionally. -/
theorem thmA {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) : ThmA q :=
  thmA_of_jackson hq hq0 (jacksonSum hq hq0)

/-- **Theorem B**, unconditionally. -/
theorem thmB {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) : ThmB q :=
  thmB_of_jackson hq hq0 (jacksonSum hq hq0)

theorem thmC_i_of_jackson {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q)
    {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 2) a b c 0 0 1
      = rhsA q z a b (c + 1) - q ^ (c + 1) * rhsA q (q * z) a b (c + 1) :=
  thmC_i hq hq0 (thmA_of_jackson hq hq0 hJ) hz a b c

theorem thmC_ii_of_jackson {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) (hJ : JacksonSum q)
    {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 1) a b c 0 1 1
      = rhsB q z a b c - q ^ (a + 1) * rhsB q (z / q) a b c :=
  thmC_ii hq hq0 (thmB_of_jackson hq hq0 hJ) hz a b c

/-- **Theorem C (i)**, unconditionally. -/
theorem thmC_i' {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 2) a b c 0 0 1
      = rhsA q z a b (c + 1) - q ^ (c + 1) * rhsA q (q * z) a b (c + 1) :=
  thmC_i_of_jackson hq hq0 (jacksonSum hq hq0) hz a b c

/-- **Theorem C (ii)**, unconditionally. -/
theorem thmC_ii' {q : K} (hq : NotRootOfUnity q) (hq0 : q ≠ 0) {z : K} (hz : z ≠ 0) (a b c : ℕ) :
    (1 - q ^ (a + c + 1)) * dixonSum q z (a + b + c + 1) a b c 0 1 1
      = rhsB q z a b c - q ^ (a + 1) * rhsB q (z / q) a b c :=
  thmC_ii_of_jackson hq hq0 (jacksonSum hq hq0) hz a b c

end QPent

#print axioms QPent.jacksonSum
#print axioms QPent.thmA
#print axioms QPent.thmB
#print axioms QPent.thmC_i'
#print axioms QPent.thmC_ii'
#print axioms QPent.thmA_of_jackson
#print axioms QPent.thmC_i_of_jackson
#print axioms QPent.thmB_of_jackson
#print axioms QPent.thmC_ii_of_jackson
#print axioms QPent.lemma2
#print axioms QPent.lemma1
#print axioms QPent.reduction_011
#print axioms QPent.thmB_112
#print axioms QPent.thmA_222
