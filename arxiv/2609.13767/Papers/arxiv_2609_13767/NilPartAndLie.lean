module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.AssociativePart
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Nilpotent Part, Lie Multiplication, and Canonical Form (Sections 4–5)

Formalization of Section 4 and Section 5 of
*Dedekind Poisson Algebras over Arbitrary Fields* (`arXiv:2609.13767`) by A. I. Plakosh and
O. O. Pypka.

## Main declarations

### Section 4: The nilpotent part
- `Papers.arxiv_2609_13767.nilAnnihilatorSubmodule`: associative annihilator $\mathrm{Ann}(N)$
  embedded inside `P`.
- `Papers.arxiv_2609_13767.lemma_x3_zero`: every $x \in N$ satisfies $x^3 = 0$.
- `Papers.arxiv_2609_13767.lemma_ann_squarezero`: for $x \in N$,
  $x^2 = 0 \iff x \in \mathrm{Ann}(N)$.
- `Papers.arxiv_2609_13767.lemma_xN_line`: if $x \in N$ and $x^2 \neq 0$, then
  $x N \subseteq F x^2$.
- `Papers.arxiv_2609_13767.prop_N2`: either $N^2 = 0$, or $\dim_F N^2 = 1$ and $N^3 = 0$;
  moreover if $a^2 = c \neq 0$ then $N^2 = F c$ and $c \in \mathrm{Ann}(N)$.
- `Papers.arxiv_2609_13767.thm_assoc_structure`: complete associative structure theorem for
  $P(+,\cdot)$.

### Section 5: The Lie multiplication and canonical form
- `Papers.arxiv_2609_13767.lemma_idempotent_central`: every idempotent of $P(+,\cdot)$ is
  Lie-central.
- `Papers.arxiv_2609_13767.nilIdealSubmodule_isNonUnitalPoissonIdeal`,
  `Papers.arxiv_2609_13767.prop_derived_in_N2`: $N$ is a Poisson ideal and
  $[P, P] = [N, N] \subseteq N^2$.
- `Papers.arxiv_2609_13767.cor_N2_zero_lie_zero`: if $N^2 = 0$, then $[P, P] = 0$.
- `Papers.arxiv_2609_13767.lemma_c_central`, `Papers.arxiv_2609_13767.lemma_ann_central`: when
  $N^2 = F c \neq 0$, $F c$ and $\mathrm{Ann}(N)$ lie in $\zeta(P(+,[\,,\,]))$.
- `Papers.arxiv_2609_13767.prop_canonical_form`: decomposition $N = V \oplus Z \oplus F c$ with
  symmetric anisotropic bilinear form $\beta$ and alternating bilinear form $\omega$ satisfying
  $u v = \beta(u, v) c$ and $[u, v] = \omega(u, v) c$.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Section 4:
  - `\label{lem:x3zero}`: `Papers.arxiv_2609_13767.lemma_x3_zero`.
  - `\label{lem:ann-squarezero}`: `Papers.arxiv_2609_13767.lemma_ann_squarezero`.
  - `\label{lem:xN-line}`: `Papers.arxiv_2609_13767.lemma_xN_line`.
  - `\label{prop:N2}`: `Papers.arxiv_2609_13767.prop_N2`.
  - `\label{thm:assoc-structure}`: `Papers.arxiv_2609_13767.thm_assoc_structure`.
- Section 5:
  - `\label{lem:idempotent-central}`: `Papers.arxiv_2609_13767.lemma_idempotent_central`.
  - `\label{prop:derived-in-N2}`: `Papers.arxiv_2609_13767.prop_derived_in_N2`.
  - `\label{cor:N2zero-Liezero}`: `Papers.arxiv_2609_13767.cor_N2_zero_lie_zero`.
  - `\label{lem:c-central}`: `Papers.arxiv_2609_13767.lemma_c_central`.
  - `\label{lem:ann-central}`: `Papers.arxiv_2609_13767.lemma_ann_central`.
  - `\label{prop:canonical-form}`: `Papers.arxiv_2609_13767.prop_canonical_form`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13767

section NilAnnihilator

variable (F P : Type*) [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- The associative annihilator `NonAssocAlgebra.annihilator F (nilSubalgebra F P)` viewed as a
submodule of `P`. -/
def nilAnnihilatorSubmodule : Submodule F P :=
  (NonAssocAlgebra.annihilator F (nilSubalgebra F P)).map
    (SMulMemClass.subtype (nilSubalgebra F P))

/-- Definitional unfolding of `Papers.arxiv_2609_13767.nilAnnihilatorSubmodule`. -/
theorem nilAnnihilatorSubmodule_def :
    nilAnnihilatorSubmodule F P =
      (NonAssocAlgebra.annihilator F (nilSubalgebra F P)).map
        (SMulMemClass.subtype (nilSubalgebra F P)) := rfl

variable {F P}

/-- `nilAnnihilatorSubmodule F P` is contained in `nilIdealSubmodule F P`. -/
theorem nilAnnihilatorSubmodule_le_nilIdealSubmodule :
    nilAnnihilatorSubmodule F P ≤ nilIdealSubmodule F P := by
  intro x hx
  rcases Submodule.mem_map.mp hx with ⟨u, _, rfl⟩
  exact u.2

/-- Membership characterization for `Papers.arxiv_2609_13767.nilAnnihilatorSubmodule F P`. -/
@[simp, grind =]
theorem mem_nilAnnihilatorSubmodule_iff {x : P} :
    x ∈ nilAnnihilatorSubmodule F P ↔
      x ∈ nilIdealSubmodule F P ∧ ∀ y ∈ nilIdealSubmodule F P, x * y = 0 := by
  constructor
  · intro hx
    rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    refine ⟨u.2, fun y hy ↦ ?_⟩
    have h := (NonAssocAlgebra.mem_annihilator_iff.mp hu ⟨y, hy⟩).1
    exact congrArg Subtype.val h
  · rintro ⟨hx, hmul⟩
    refine Submodule.mem_map.mpr ⟨(⟨x, hx⟩ : nilSubalgebra F P), ?_, rfl⟩
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    refine ⟨Subtype.ext (hmul y.1 y.2), Subtype.ext ?_⟩
    change (y : P) * x = 0
    rw [mul_comm]
    exact hmul y.1 y.2

end NilAnnihilator

section SectionFour

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

private theorem principalPow_mul_two_local (a : P) {k : ℕ} (hk : 1 ≤ k) :
    NonAssocAlgebra.principalPow (a * a) k = NonAssocAlgebra.principalPow a (2 * k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ (a * a) (by omega), ih,
      show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega,
      NonAssocAlgebra.principalPow_add a (by omega) (by omega),
      NonAssocAlgebra.principalPow_succ a le_rfl, NonAssocAlgebra.principalPow_one]

private theorem principalPow_eq_zero_of_le {x : P} {m r : ℕ} (hm : 1 ≤ m)
    (hm0 : NonAssocAlgebra.principalPow x m = 0) (hmr : m ≤ r) :
    NonAssocAlgebra.principalPow x r = 0 := by
  rcases eq_or_lt_of_le hmr with rfl | hlt
  · exact hm0
  · have hdr : 1 ≤ r - m := by omega
    rw [show r = m + (r - m) by omega, NonAssocAlgebra.principalPow_add x hm hdr, hm0, zero_mul]

/-- Every nilpotent element `x ∈ nilIdealSubmodule F P` of a Dedekind Poisson algebra satisfies
`x * x * x = 0`. -/
theorem lemma_x3_zero {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {x : P} (hx : x ∈ nilIdealSubmodule F P) :
    x * x * x = 0 := by
  classical
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul, zero_mul]
  · change NonAssocAlgebra.IsNilpotentElem x at hx
    let m : ℕ := Nat.find hx
    have hm_spec : 1 ≤ m ∧ NonAssocAlgebra.principalPow x m = 0 := Nat.find_spec hx
    have hm1 : 1 ≤ m := hm_spec.1
    have hm0 : NonAssocAlgebra.principalPow x m = 0 := hm_spec.2
    have hm_ne1 : m ≠ 1 := by
      intro h
      rw [h, NonAssocAlgebra.principalPow_one] at hm0
      exact hx0 hm0
    have hm_ge2 : 2 ≤ m := by omega
    by_cases hm_le3 : m ≤ 3
    · have : m = 2 ∨ m = 3 := by omega
      rcases this with h2 | h3
      · rw [h2, NonAssocAlgebra.principalPow_succ x le_rfl,
          NonAssocAlgebra.principalPow_one] at hm0
        rw [hm0, zero_mul]
      · rw [h3, NonAssocAlgebra.principalPow_succ x (by omega),
          NonAssocAlgebra.principalPow_succ x le_rfl, NonAssocAlgebra.principalPow_one] at hm0
        exact hm0
    · have hm_ge4 : 4 ≤ m := by omega
      have hm_pred : NonAssocAlgebra.principalPow x (m - 1) ≠ 0 := by
        intro h0
        have hmin := Nat.find_min hx (m := m - 1) (by omega)
        exact hmin ⟨by omega, h0⟩
      let B2 : NonUnitalSubalgebra F P := NonUnitalAlgebra.adjoin F ({x * x} : Set P)
      have hB2_id : NonAssocAlgebra.IsTwoSidedIdealSubmodule F B2.toSubmodule :=
        (prop_assoc_subalgebra_ideal hB hD B2).2
      have hx2 : x * x ∈ B2 := NonUnitalAlgebra.self_mem_adjoin_singleton F (x * x)
      have hx3_mem : NonAssocAlgebra.principalPow x 3 ∈ B2.toSubmodule := by
        change x * x * x ∈ B2
        rw [mul_comm (x * x) x]
        exact hB2_id.1 x (x * x) hx2
      have hB2_span : B2.toSubmodule =
          Submodule.span F {z : P | ∃ k ≥ 1, NonAssocAlgebra.principalPow (x * x) k = z} := by
        rw [← hB.poissonAdjoin_singleton_eq_adjoin (x * x)]
        exact hB.poissonAdjoin_singleton_eq_span_principalPow (x * x)
      rw [hB2_span, Submodule.mem_span_set] at hx3_mem
      rcases hx3_mem with ⟨f, hsupp, hsum⟩
      let g : P → ℕ := fun z ↦ if h : ∃ k ≥ 1, NonAssocAlgebra.principalPow (x * x) k = z
        then Classical.choose h else 1
      have hg_spec : ∀ z ∈ f.support,
          1 ≤ g z ∧ NonAssocAlgebra.principalPow x (2 * g z) = z := by
        intro z hz
        have hzs := hsupp hz
        simp only [Set.mem_ofPred_eq] at hzs
        have hg_eq : g z = Classical.choose hzs := by simp only [g, hzs, ↓reduceDIte]
        rw [hg_eq]
        have hspec := Classical.choose_spec hzs
        refine ⟨hspec.1, ?_⟩
        rw [← principalPow_mul_two_local x hspec.1, hspec.2]
      have hsum_split : NonAssocAlgebra.principalPow x 3 =
          (∑ z ∈ f.support.filter (fun z ↦ g z = 1), f z • z) +
            (∑ z ∈ f.support.filter (fun z ↦ 2 ≤ g z), f z • z) := by
        rw [← hsum, Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun z ↦ g z = 1)]
        congr 1
        refine Finset.sum_congr (Finset.filter_congr fun z hz ↦ ?_) fun _ _ ↦ rfl
        have hgz1 := (hg_spec z hz).1
        omega
      let c1 : F := ∑ z ∈ f.support.filter (fun z ↦ g z = 1), f z
      have hpart1 : (∑ z ∈ f.support.filter (fun z ↦ g z = 1), f z • z) =
          c1 • NonAssocAlgebra.principalPow x 2 := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun z hz ↦ ?_
        have hzf := Finset.mem_filter.mp hz
        have hzeq := (hg_spec z hzf.1).2
        rw [hzf.2, mul_one] at hzeq
        rw [← hzeq]
      have hmul_pred : NonAssocAlgebra.principalPow x 3 * NonAssocAlgebra.principalPow x (m - 3) =
          c1 • NonAssocAlgebra.principalPow x (m - 1) := by
        have hm3 : 1 ≤ m - 3 := by omega
        calc
          NonAssocAlgebra.principalPow x 3 * NonAssocAlgebra.principalPow x (m - 3)
            = ((∑ z ∈ f.support.filter (fun z ↦ g z = 1), f z • z) +
                (∑ z ∈ f.support.filter (fun z ↦ 2 ≤ g z), f z • z)) *
                  NonAssocAlgebra.principalPow x (m - 3) := by rw [← hsum_split]
          _ = c1 • (NonAssocAlgebra.principalPow x 2 * NonAssocAlgebra.principalPow x (m - 3)) +
                ∑ z ∈ f.support.filter (fun z ↦ 2 ≤ g z),
                  f z • (z * NonAssocAlgebra.principalPow x (m - 3)) := by
              rw [add_mul, hpart1, smul_mul_assoc, Finset.sum_mul]
              congr 1
              refine Finset.sum_congr rfl fun z _ ↦ smul_mul_assoc _ _ _
          _ = c1 • NonAssocAlgebra.principalPow x (m - 1) + 0 := by
              congr 1
              · rw [← NonAssocAlgebra.principalPow_add x (by omega) hm3]
                exact congrArg (c1 • NonAssocAlgebra.principalPow x ·) (by omega)
              · refine Finset.sum_eq_zero fun z hz ↦ ?_
                rcases Finset.mem_filter.mp hz with ⟨hz_supp, hgz2⟩
                have hgz := hg_spec z hz_supp
                have h2g : 1 ≤ 2 * g z := by omega
                have hle_m : m ≤ 2 * g z + (m - 3) := by omega
                rw [← hgz.2, ← NonAssocAlgebra.principalPow_add x h2g hm3,
                  principalPow_eq_zero_of_le hm1 hm0 hle_m, smul_zero]
          _ = c1 • NonAssocAlgebra.principalPow x (m - 1) := add_zero _
      have hlhs0 :
          NonAssocAlgebra.principalPow x 3 * NonAssocAlgebra.principalPow x (m - 3) = 0 := by
        rw [← NonAssocAlgebra.principalPow_add x (by omega) (by omega)]
        exact principalPow_eq_zero_of_le hm1 hm0 (by omega)
      rw [hlhs0] at hmul_pred
      have hc1_0 : c1 = 0 := (smul_eq_zero.mp hmul_pred.symm).resolve_right hm_pred
      have hx3_tail :
          NonAssocAlgebra.principalPow x 3 =
            ∑ z ∈ f.support.filter (fun z ↦ 2 ≤ g z), f z • z := by
        rw [hsum_split, hpart1, hc1_0, zero_smul, zero_add]
      exfalso
      by_cases hm4 : m = 4
      · have hx3_zero' : NonAssocAlgebra.principalPow x 3 = 0 := by
          rw [hx3_tail]
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          rcases Finset.mem_filter.mp hz with ⟨hz_supp, hgz2⟩
          have hgz := hg_spec z hz_supp
          have hle_m : m ≤ 2 * g z := by omega
          rw [← hgz.2, principalPow_eq_zero_of_le hm1 hm0 hle_m, smul_zero]
        apply hm_pred
        rw [hm4]
        exact hx3_zero'
      · have hm4' : 1 ≤ m - 4 := by omega
        have hprod : NonAssocAlgebra.principalPow x 3 * NonAssocAlgebra.principalPow x (m - 4) =
            0 := by
          rw [hx3_tail, Finset.sum_mul]
          refine Finset.sum_eq_zero fun z hz ↦ ?_
          rcases Finset.mem_filter.mp hz with ⟨hz_supp, hgz2⟩
          have hgz := hg_spec z hz_supp
          have h2g : 1 ≤ 2 * g z := by omega
          have hle_m : m ≤ 2 * g z + (m - 4) := by omega
          rw [smul_mul_assoc, ← hgz.2, ← NonAssocAlgebra.principalPow_add x h2g hm4',
            principalPow_eq_zero_of_le hm1 hm0 hle_m, smul_zero]
        rw [← NonAssocAlgebra.principalPow_add x (by omega) hm4'] at hprod
        have hidx : 3 + (m - 4) = m - 1 := by omega
        rw [hidx] at hprod
        exact hm_pred hprod

/-- Every nilpotent element `x ∈ nilIdealSubmodule F P` of a Dedekind Poisson algebra satisfies
`NonAssocAlgebra.principalPow x k = 0` for all `k ≥ 3`. -/
theorem lemma_principalPow_ge_three_zero_of_mem_nil {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {x : P} (hx : x ∈ nilIdealSubmodule F P) {k : ℕ} (hk : 3 ≤ k) :
    NonAssocAlgebra.principalPow x k = 0 := by
  have hx3 : NonAssocAlgebra.principalPow x 3 = 0 := lemma_x3_zero hB hD hx
  exact principalPow_eq_zero_of_le (m := 3) (by omega) hx3 hk

private def sqZeroSubalgebra (x : P) (hx2 : x * x = 0) : NonUnitalSubalgebra F P where
  toSubmodule := Submodule.span F ({x} : Set P)
  mul_mem' {u v} hu hv := by
    rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
    rw [smul_mul_assoc, mul_smul_comm, hx2, smul_zero, smul_zero]
    exact Submodule.zero_mem _

end SectionFour

section AnnSquareZeroHelper

private theorem mul_principalPow_of_mul_eq_smul {F P : Type*} [Field F] [NonUnitalCommRing P]
    [Module F P] [IsScalarTower F P P] (x y : P) {c : F}
    (hxy : x * y = c • x) {k : ℕ} (hk : 1 ≤ k) :
    x * NonAssocAlgebra.principalPow y k = (c ^ k) • x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero => simpa using hxy
  | succ m ih =>
    rw [NonAssocAlgebra.principalPow_succ y (by omega), ← mul_assoc, ih,
      smul_mul_assoc, hxy, smul_smul, ← pow_succ]

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- In a Dedekind Poisson algebra `(P, B)`, if `x : P` satisfies `x * x = 0`,
then `x * y = 0` for all `y ∈ nilIdealSubmodule F P`. -/
theorem lemma_mul_eq_zero_of_sq_eq_zero_mem_nil {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {x y : P} (hx2 : x * x = 0)
    (hy : y ∈ nilIdealSubmodule F P) : x * y = 0 := by
  by_cases hx0 : x = 0
  · rw [hx0, zero_mul]
  · have hspan_id :
        NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({x} : Set P)) :=
      (prop_assoc_subalgebra_ideal hB hD (sqZeroSubalgebra x hx2)).2
    have hmem : x * y ∈ Submodule.span F ({x} : Set P) :=
      hspan_id.2 x (Submodule.subset_span (Set.mem_singleton x)) y
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    rcases (mem_nilIdealSubmodule_iff.mp hy) with ⟨m, hm, hym⟩
    have hpow := mul_principalPow_of_mul_eq_smul x y hc.symm hm
    rw [hym, mul_zero] at hpow
    have hc0 : c = 0 := eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hpow.symm).resolve_right hx0)
    rw [← hc, hc0, zero_smul]

/-- For `x` in the nil ideal `N = nilSubalgebra F P` of a Dedekind Poisson algebra,
`x * x = 0 ↔ x ∈ Ann(N)`. -/
theorem lemma_ann_squarezero {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) (x : nilSubalgebra F P) :
    (x * x = 0 ↔ x ∈ NonAssocAlgebra.annihilator F (nilSubalgebra F P)) ∧
      ((NonAssocAlgebra.annihilator F (nilSubalgebra F P) : Set (nilSubalgebra F P)) =
        {a : nilSubalgebra F P | a * a = 0}) := by
  have hiff : ∀ a : nilSubalgebra F P,
      a * a = 0 ↔ a ∈ NonAssocAlgebra.annihilator F (nilSubalgebra F P) := by
    intro a
    refine ⟨fun ha2 ↦ NonAssocAlgebra.mem_annihilator_iff.mpr fun y ↦ ?_,
      fun ha ↦ (NonAssocAlgebra.mem_annihilator_iff.mp ha a).1⟩
    have haP2 : (a : P) * (a : P) = 0 := congrArg Subtype.val ha2
    have hay : (a : P) * (y : P) = 0 :=
      lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD haP2 y.2
    refine ⟨Subtype.ext hay, Subtype.ext ?_⟩
    change (y : P) * (a : P) = 0
    rw [mul_comm]
    exact hay
  refine ⟨hiff x, ?_⟩
  ext a
  exact (hiff a).symm

/-- In a Dedekind Poisson algebra, any element `z ∈ nilAnnihilatorSubmodule F P` annihilates all of
`P` (`z * p = 0` for all `p : P`). -/
theorem lemma_mul_eq_zero_of_mem_nilAnnihilator {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {z : P} (hz : z ∈ nilAnnihilatorSubmodule F P) (p : P) : z * p = 0 := by
  have hz_mem := mem_nilAnnihilatorSubmodule_iff.mp hz
  rcases prop_idempotent_nil hB hD with ⟨E, hcomp, hE⟩
  have hsup := hcomp.codisjoint.eq_top
  have hp : p ∈ E ⊔ nilIdealSubmodule F P := hsup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hp with ⟨ePart, hePart, nPart, hnPart, rfl⟩
  rw [mul_add]
  have hn0 : z * nPart = 0 := hz_mem.2 nPart hnPart
  have he0 : z * ePart = 0 := by
    rcases hE with rfl | ⟨e, _, he, rfl, heN⟩
    · rw [(Submodule.mem_bot F).mp hePart, mul_zero]
    · rcases Submodule.mem_span_singleton.mp hePart with ⟨α, rfl⟩
      rw [mul_smul_comm, mul_comm z e, heN z hz_mem.1, smul_zero]
  rw [he0, hn0, add_zero]

private def twoGenNilSubalgebra {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {x : P} (hx : x ∈ nilIdealSubmodule F P) :
    NonUnitalSubalgebra F P where
  toSubmodule := Submodule.span F ({x, x * x} : Set P)
  mul_mem' {u v} hu hv := by
    have hx3 : x * x * x = 0 := lemma_x3_zero hB hD hx
    have hx4 : (x * x) * (x * x) = 0 := by rw [← mul_assoc, hx3, zero_mul]
    have hx3' : x * (x * x) = 0 := by rw [← mul_assoc, hx3]
    have hmem_span : ∀ w : P, w ∈ Submodule.span F ({x, x * x} : Set P) →
        ∃ a b : F, w = a • x + b • (x * x) := by
      intro w hw
      rw [Submodule.mem_span_pair] at hw
      rcases hw with ⟨a, b, rfl⟩
      exact ⟨a, b, rfl⟩
    rcases hmem_span u hu with ⟨a₁, b₁, rfl⟩
    rcases hmem_span v hv with ⟨a₂, b₂, rfl⟩
    have hprod : (a₁ • x + b₁ • (x * x)) * (a₂ • x + b₂ • (x * x)) = (a₁ * a₂) • (x * x) := by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, hx3, hx3', hx4,
        smul_zero, add_zero]
      rw [mul_comm a₂ a₁]
    rw [hprod]
    exact Submodule.smul_mem _ (a₁ * a₂) (Submodule.subset_span (by simp))

/-- If `x ∈ nilIdealSubmodule F P` and `x * x ≠ 0` in a Dedekind Poisson algebra, then
`x * y ∈ span F {x * x}` for every `y ∈ nilIdealSubmodule F P`. -/
theorem lemma_xN_line {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {x y : P} (hx : x ∈ nilIdealSubmodule F P) (hx2 : x * x ≠ 0)
    (hy : y ∈ nilIdealSubmodule F P) :
    x * y ∈ Submodule.span F ({x * x} : Set P) := by
  have hS_id :
      NonAssocAlgebra.IsTwoSidedIdealSubmodule F (Submodule.span F ({x, x * x} : Set P)) :=
    (prop_assoc_subalgebra_ideal hB hD (twoGenNilSubalgebra hB hD hx)).2
  have hxy_mem : x * y ∈ Submodule.span F ({x, x * x} : Set P) :=
    hS_id.2 x (Submodule.subset_span (by simp)) y
  rw [Submodule.mem_span_pair] at hxy_mem
  rcases hxy_mem with ⟨α, β, hxy⟩
  have hx3 : x * x * x = 0 := lemma_x3_zero hB hD hx
  have hx4 : (x * x) * (x * x) = 0 := by rw [← mul_assoc, hx3, zero_mul]
  have hx2_y : (x * x) * y = 0 := lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD hx4 hy
  have hmul : (x * x) * y = α • (x * x) := by
    calc
      (x * x) * y = x * (x * y) := mul_assoc x x y
      _ = x * (α • x + β • (x * x)) := by rw [hxy]
      _ = α • (x * x) + β • (x * (x * x)) := by rw [mul_add, mul_smul_comm, mul_smul_comm]
      _ = α • (x * x) := by rw [← mul_assoc, hx3, smul_zero, add_zero]
  rw [hx2_y] at hmul
  have hα : α = 0 := (smul_eq_zero.mp hmul.symm).resolve_right hx2
  rw [← hxy, hα, zero_smul, zero_add]
  exact Submodule.smul_mem _ β (Submodule.subset_span (Set.mem_singleton _))

/-- If `a : nilSubalgebra F P` satisfies `a * a ≠ 0`, then `N^2 = F (a * a)` and
`a * a ∈ Ann(N)`. -/
theorem lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {a : nilSubalgebra F P} (ha2 : a * a ≠ 0) :
    NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F ({a * a} : Set _) ∧
      a * a ∈ NonAssocAlgebra.annihilator F (nilSubalgebra F P) := by
  have ha2P : (a : P) * (a : P) ≠ 0 := Subtype.coe_ne_coe.mpr ha2
  have hsq_in_span : ∀ y : nilSubalgebra F P,
      y * y ∈ Submodule.span F ({a * a} : Set (nilSubalgebra F P)) := by
    intro y
    by_cases hy2 : y * y = 0
    · rw [hy2]; exact zero_mem _
    · have hy2P : (y : P) * (y : P) ≠ 0 := Subtype.coe_ne_coe.mpr hy2
      by_cases hay : (a : P) * (y : P) ≠ 0
      · have hay_a := lemma_xN_line hB hD a.2 ha2P y.2
        have hay_y : (a : P) * (y : P) ∈ Submodule.span F ({(y : P) * (y : P)} : Set P) := by
          have h := lemma_xN_line hB hD y.2 hy2P a.2
          rwa [mul_comm (y : P) (a : P)] at h
        rcases Submodule.mem_span_singleton.mp hay_a with ⟨α, hα⟩
        rcases Submodule.mem_span_singleton.mp hay_y with ⟨β, hβ⟩
        have hβ0 : β ≠ 0 := by
          intro h
          rw [h, zero_smul] at hβ
          exact hay hβ.symm
        refine Submodule.mem_span_singleton.mpr ⟨β⁻¹ * α, Subtype.ext ?_⟩
        change (β⁻¹ * α) • ((a : P) * (a : P)) = (y : P) * (y : P)
        rw [mul_smul, hα, ← hβ, inv_smul_smul₀ hβ0]
      · have hay0 : (a : P) * (y : P) = 0 := not_not.mp hay
        let x : P := (a : P) + (y : P)
        have hx_nil : x ∈ nilIdealSubmodule F P :=
          (nilIdealSubmodule F P).add_mem a.2 y.2
        have hxa : x * (a : P) = (a : P) * (a : P) := by
          simp only [x, add_mul, mul_comm (y : P) (a : P), hay0, add_zero]
        have hx2_ne : x * x ≠ 0 := by
          intro hx2
          have h0 := lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD hx2 a.2
          rw [hxa] at h0
          exact ha2P h0
        have hc_mem : (a : P) * (a : P) ∈ Submodule.span F ({x * x} : Set P) := by
          rw [← hxa]
          exact lemma_xN_line hB hD hx_nil hx2_ne a.2
        rcases Submodule.mem_span_singleton.mp hc_mem with ⟨γ, hγ⟩
        have hγ0 : γ ≠ 0 := by
          intro h
          rw [h, zero_smul] at hγ
          exact ha2P hγ.symm
        have hx2_mem : x * x ∈ Submodule.span F ({(a : P) * (a : P)} : Set P) :=
          Submodule.mem_span_singleton.mpr ⟨γ⁻¹, by rw [← hγ, inv_smul_smul₀ hγ0]⟩
        have hx2_eq : x * x = (a : P) * (a : P) + (y : P) * (y : P) := by
          simp only [x, add_mul, mul_add, hay0, mul_comm (y : P) (a : P), add_zero, zero_add]
        have hy2_eq : (y : P) * (y : P) = x * x - (a : P) * (a : P) :=
          eq_sub_of_add_eq' hx2_eq.symm
        have hy2_memP : (y : P) * (y : P) ∈ Submodule.span F ({(a : P) * (a : P)} : Set P) := by
          rw [hy2_eq]
          exact Submodule.sub_mem _ hx2_mem (Submodule.subset_span (Set.mem_singleton _))
        rcases Submodule.mem_span_singleton.mp hy2_memP with ⟨δ, hδ⟩
        exact Submodule.mem_span_singleton.mpr ⟨δ, Subtype.ext hδ⟩
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
    intro u _ v _
    by_cases hu2 : u * u = 0
    · have huv0 : u * v = 0 := Subtype.ext
        (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD (congrArg Subtype.val hu2) v.2)
      rw [huv0]
      exact zero_mem _
    · have huv_u := lemma_xN_line hB hD u.2 (Subtype.coe_ne_coe.mpr hu2) v.2
      rcases Submodule.mem_span_singleton.mp huv_u with ⟨μ, hμ⟩
      rcases Submodule.mem_span_singleton.mp (hsq_in_span u) with ⟨ν, hν⟩
      refine Submodule.mem_span_singleton.mpr ⟨μ * ν, Subtype.ext ?_⟩
      change (μ * ν) • ((a : P) * (a : P)) = (u : P) * (v : P)
      have hνP : ν • ((a : P) * (a : P)) = (u : P) * (u : P) := congrArg Subtype.val hν
      rw [mul_smul, hνP, hμ]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact NonAssocAlgebra.mul_mem_squareSubmodule a a
  · rw [← (lemma_ann_squarezero hB hD (a * a)).1]
    refine Subtype.ext ?_
    change ((a : P) * (a : P)) * ((a : P) * (a : P)) = 0
    rw [← mul_assoc, lemma_x3_zero hB hD a.2, zero_mul]

/-- In a Dedekind Poisson algebra, `N^3 = ⊥`
(`NonAssocAlgebra.lowerPower F (nilSubalgebra F P) 3 = ⊥`). -/
theorem lemma_lowerPower_three_nilSubalgebra_eq_bot {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    NonAssocAlgebra.lowerPower F (nilSubalgebra F P) 3 = ⊥ := by
  rw [NonAssocAlgebra.lowerPower_succ_eq_mulSubmodule_top F (nilSubalgebra F P) (by omega),
    NonAssocAlgebra.lowerPower_two, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
  intro u hu v _
  by_cases ha : ∃ a : nilSubalgebra F P, a * a ≠ 0
  · rcases ha with ⟨a, ha2⟩
    have ⟨hsq, hann⟩ := lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2
    rw [hsq] at hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨α, rfl⟩
    rw [smul_mul_assoc, (NonAssocAlgebra.mem_annihilator_iff.mp hann v).1, smul_zero,
      Submodule.mem_bot]
  · push Not at ha
    have hsq0 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥ := by
      rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      have hx2 : (x : P) * (x : P) = 0 := congrArg Subtype.val (ha x)
      rw [Submodule.mem_bot]
      exact Subtype.ext (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD hx2 y.2)
    rw [hsq0] at hu
    rw [(Submodule.mem_bot F).mp hu, zero_mul, Submodule.mem_bot]

/-- Either `N^2 = 0`, or `dim_F N^2 = 1` and `N^3 = 0`; moreover if `a^2 = c ≠ 0`, then
`N^2 = F c` and `c ∈ Ann(N)`. -/
theorem prop_N2 {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥ ∨
      (Module.finrank F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) = 1 ∧
        NonAssocAlgebra.lowerPower F (nilSubalgebra F P) 3 = ⊥)) ∧
    (∀ a : nilSubalgebra F P, a * a ≠ 0 →
      NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {a * a} ∧
        a * a ∈ NonAssocAlgebra.annihilator F (nilSubalgebra F P)) := by
  refine ⟨?_, fun a ha ↦ lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha⟩
  by_cases hsq : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥
  · exact Or.inl hsq
  · have hex : ∃ a : nilSubalgebra F P, a * a ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hsq
      rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      rw [Submodule.mem_bot]
      exact Subtype.ext
        (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD (congrArg Subtype.val (hnot x)) y.2)
    rcases hex with ⟨a, ha2⟩
    have ⟨hspan, _⟩ := lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2
    refine Or.inr ⟨?_, lemma_lowerPower_three_nilSubalgebra_eq_bot hB hD⟩
    rw [hspan]
    exact finrank_span_singleton ha2

/-- **Associative structure theorem**: for any Dedekind Poisson algebra `(P, B)` over an arbitrary
field `F`, `P(+,\cdot) = E ⊕ N` where `N = nilIdealSubmodule F P` is the unique nil ideal,
`E = 0` or `E = F e` (`e^2 = e`, `e N = 0`, unique nonzero idempotent), `N^3 = 0`, `dim_F N^2 ≤ 1`,
and `Ann(N) = {x ∈ N | x^2 = 0}`. -/
theorem thm_assoc_structure {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    (∃ E : Submodule F P, IsCompl E (nilIdealSubmodule F P) ∧
      (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
        ∀ n ∈ nilIdealSubmodule F P, e * n = 0)) ∧
    NonAssocAlgebra.lowerPower F (nilSubalgebra F P) 3 = ⊥ ∧
    (Module.Finite F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) ∧
      Module.rank F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) ≤ 1 ∧
      Module.finrank F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) ≤ 1) ∧
    ((NonAssocAlgebra.annihilator F (nilSubalgebra F P) : Set (nilSubalgebra F P)) =
      {x : nilSubalgebra F P | x * x = 0}) ∧
    (∀ {e f : P}, e ≠ 0 → e * e = e → f ≠ 0 → f * f = f → e = f) := by
  refine ⟨prop_idempotent_nil hB hD, lemma_lowerPower_three_nilSubalgebra_eq_bot hB hD, ?_, ?_,
    fun he0 he hf0 hf ↦ lemma_unique_idempotent hB hD he0 he hf0 hf⟩
  · rcases (prop_N2 hB hD).1 with hbot | ⟨hdim, _⟩
    · have hlt : Module.rank F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) <
          Cardinal.aleph0 := by
        rw [hbot, rank_bot]
        exact Cardinal.aleph0_pos
      refine ⟨Module.rank_lt_aleph0_iff.mp hlt, ?_, ?_⟩
      · rw [hbot, rank_bot]
        exact zero_le_one
      · rw [hbot, finrank_bot]
        exact Nat.zero_le 1
    · have hfinite : Module.Finite F (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)) :=
        Module.finite_of_finrank_pos (by omega)
      refine ⟨hfinite, ?_, by omega⟩
      rw [← Module.finrank_eq_rank, hdim, Nat.cast_one]
  · exact (lemma_ann_squarezero hB hD 0).2

end AnnSquareZeroHelper

section IdempotentCentral

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]

/-- Every idempotent `e` of `P(+,\cdot)` lies in the Lie center `B.lieCenter`. -/
theorem lemma_idempotent_central {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    {e : P} (he : e * e = e) : e ∈ B.lieCenter :=
  hB.mem_lieCenter_of_isIdempotent he

end IdempotentCentral

section SectionFive

variable {F P : Type*} [Field F] [NonUnitalCommRing P] [Module F P]
  [IsScalarTower F P P] [SMulCommClass F P P]

/-- In a Dedekind Poisson algebra `(P, B)`, the nil ideal `nilIdealSubmodule F P` is a Poisson
ideal. -/
theorem nilIdealSubmodule_isNonUnitalPoissonIdeal {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.IsNonUnitalPoissonIdeal (nilIdealSubmodule F P) := by
  refine ⟨fun x y hy ↦ (isTwoSidedIdealSubmodule_nilIdealSubmodule F P).1 x y hy, fun p n hn ↦ ?_⟩
  rcases prop_idempotent_nil hB hD with ⟨_, hcomp, hE⟩
  rcases hE with rfl | ⟨e, he0, he, _, heN⟩
  · have hNtop : nilIdealSubmodule F P = ⊤ := by
      rw [← hcomp.codisjoint.eq_top, bot_sup_eq]
    rw [hNtop]
    exact Submodule.mem_top
  · have hleib : B (e * n) p = e * B n p + n * B e p := hB.leibniz_left e n p
    rw [heN n hn, map_zero, LinearMap.zero_apply,
      lemma_idempotent_central hB he p, mul_zero, add_zero] at hleib
    have hker : B n p ∈ LinearMap.ker (LinearMap.mul F P e) := by
      rw [LinearMap.mem_ker, LinearMap.mul_apply']
      exact hleib.symm
    rw [ker_mul_eq_nilIdealSubmodule_of_isIdempotent hB hD he0 he] at hker
    rw [hB.skew p n]
    exact (nilIdealSubmodule F P).neg_mem hker

/-- In a Dedekind Poisson algebra `(P, B)`, `nilSubalgebra F P` is closed under the Poisson
bracket `B`. -/
theorem nilSubalgebra_bracket_mem {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    ∀ x ∈ nilSubalgebra F P, ∀ y ∈ nilSubalgebra F P, B x y ∈ nilSubalgebra F P :=
  fun x _ y hy ↦ (nilIdealSubmodule_isNonUnitalPoissonIdeal hB hD).2 x y hy

private theorem mem_nilSquare_of_mem_nil_and_square {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {z : P} (hzN : z ∈ nilIdealSubmodule F P)
    (hzP2 : z ∈ NonAssocAlgebra.squareSubmodule F P) :
    z ∈ (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
      (SMulMemClass.subtype (nilSubalgebra F P)) := by
  rcases prop_idempotent_nil hB hD with ⟨_, hcomp, hE⟩
  rcases hE with rfl | ⟨e, _, he, rfl, heN⟩
  · have hNtop : nilIdealSubmodule F P = ⊤ := by
      rw [← hcomp.codisjoint.eq_top, bot_sup_eq]
    have hle : NonAssocAlgebra.squareSubmodule F P ≤
        (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
          (SMulMemClass.subtype (nilSubalgebra F P)) := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro a _ b _
      have haN : a ∈ nilIdealSubmodule F P := hNtop ▸ Submodule.mem_top
      have hbN : b ∈ nilIdealSubmodule F P := hNtop ▸ Submodule.mem_top
      exact Submodule.mem_map.mpr ⟨(⟨a, haN⟩ : nilSubalgebra F P) * ⟨b, hbN⟩,
        NonAssocAlgebra.mul_mem_squareSubmodule _ _, rfl⟩
    exact hle hzP2
  · let M : Submodule F P :=
      Submodule.span F {e} ⊔
        (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
          (SMulMemClass.subtype (nilSubalgebra F P))
    have hP2_le : NonAssocAlgebra.squareSubmodule F P ≤ M := by
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro u _ v _
      have hsup := hcomp.codisjoint.eq_top
      have hu' : u ∈ Submodule.span F {e} ⊔ nilIdealSubmodule F P := hsup ▸ Submodule.mem_top
      have hv' : v ∈ Submodule.span F {e} ⊔ nilIdealSubmodule F P := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hu' with ⟨eu, heu, nu, hnu, rfl⟩
      rcases Submodule.mem_sup.mp hv' with ⟨ev, hev, nv, hnv, rfl⟩
      rcases Submodule.mem_span_singleton.mp heu with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hev with ⟨β, rfl⟩
      have heu_nv : (α • e) * nv = 0 := by rw [smul_mul_assoc, heN nv hnv, smul_zero]
      have hnu_ev : nu * (β • e) = 0 := by
        rw [mul_smul_comm, mul_comm nu e, heN nu hnu, smul_zero]
      have hmul : (α • e + nu) * (β • e + nv) = (α * β) • e + nu * nv := by
        rw [add_mul, mul_add, mul_add, heu_nv, hnu_ev, smul_mul_assoc, mul_smul_comm, he,
          smul_smul, mul_comm α β, add_zero, zero_add]
      rw [hmul]
      refine Submodule.mem_sup.mpr ⟨(α * β) • e,
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton e)), nu * nv, ?_, rfl⟩
      exact Submodule.mem_map.mpr
        ⟨(⟨nu, hnu⟩ : nilSubalgebra F P) * ⟨nv, hnv⟩,
          NonAssocAlgebra.mul_mem_squareSubmodule _ _, rfl⟩
    have hzM := hP2_le hzP2
    rcases Submodule.mem_sup.mp hzM with ⟨ePart, hePart, sqPart, hsqPart, hzEq⟩
    have hsqN : sqPart ∈ nilIdealSubmodule F P := by
      rcases Submodule.mem_map.mp hsqPart with ⟨u, _, rfl⟩
      exact u.2
    have hePartN : ePart ∈ nilIdealSubmodule F P := by
      have : ePart = z - sqPart := eq_sub_of_add_eq hzEq
      rw [this]
      exact (nilIdealSubmodule F P).sub_mem hzN hsqN
    have hePart0 : ePart = 0 := by
      have hinf : ePart ∈ Submodule.span F {e} ⊓ nilIdealSubmodule F P := ⟨hePart, hePartN⟩
      rwa [hcomp.disjoint.eq_bot, Submodule.mem_bot] at hinf
    rw [hePart0, zero_add] at hzEq
    rwa [← hzEq]

/-- In a Dedekind Poisson algebra `(P, B)`, `N` is a Poisson ideal and `[P, P] = [N, N] ⊆ N^2`. -/
theorem prop_derived_in_N2 {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) :
    B.IsNonUnitalPoissonIdeal (nilIdealSubmodule F P) ∧
      (LinearMap.restrictNonUnitalSubalgebra B (nilSubalgebra F P)
        (nilSubalgebra_bracket_mem hB hD)).derivedSubmodule.map
          (SMulMemClass.subtype (nilSubalgebra F P)) = B.derivedSubmodule ∧
      (LinearMap.restrictNonUnitalSubalgebra B (nilSubalgebra F P)
        (nilSubalgebra_bracket_mem hB hD)).derivedSubmodule ≤
          NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) := by
  have hNid := nilIdealSubmodule_isNonUnitalPoissonIdeal hB hD
  let BN := LinearMap.restrictNonUnitalSubalgebra B (nilSubalgebra F P)
    (nilSubalgebra_bracket_mem hB hD)
  refine ⟨hNid, le_antisymm ?_ ?_, ?_⟩
  · rw [Submodule.map_le_iff_le_comap, LinearMap.derivedSubmodule_le_iff]
    intro x y
    exact B.apply_mem_derivedSubmodule x.1 y.1
  · rw [LinearMap.derivedSubmodule_le_iff]
    intro x y
    rcases prop_idempotent_nil hB hD with ⟨_, hcomp, hE⟩
    rcases hE with rfl | ⟨e, _, he, rfl, _⟩
    · have hNtop : nilIdealSubmodule F P = ⊤ := by
        rw [← hcomp.codisjoint.eq_top, bot_sup_eq]
      have hxN : x ∈ nilIdealSubmodule F P := hNtop ▸ Submodule.mem_top
      have hyN : y ∈ nilIdealSubmodule F P := hNtop ▸ Submodule.mem_top
      exact Submodule.mem_map.mpr
        ⟨BN ⟨x, hxN⟩ ⟨y, hyN⟩, BN.apply_mem_derivedSubmodule _ _, rfl⟩
    · have hsup := hcomp.codisjoint.eq_top
      have hx' : x ∈ Submodule.span F {e} ⊔ nilIdealSubmodule F P := hsup ▸ Submodule.mem_top
      have hy' : y ∈ Submodule.span F {e} ⊔ nilIdealSubmodule F P := hsup ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hx' with ⟨ex, hex, nx, hnx, rfl⟩
      rcases Submodule.mem_sup.mp hy' with ⟨ey, hey, ny, hny, rfl⟩
      rcases Submodule.mem_span_singleton.mp hex with ⟨α, rfl⟩
      rcases Submodule.mem_span_singleton.mp hey with ⟨β, rfl⟩
      have he_left : ∀ z : P, B (α • e) z = 0 := fun z ↦ by
        rw [map_smul, LinearMap.smul_apply, lemma_idempotent_central hB he z, smul_zero]
      have he_right : ∀ z : P, B z (β • e) = 0 := fun z ↦ by
        rw [hB.skew z (β • e), map_smul, LinearMap.smul_apply,
          lemma_idempotent_central hB he z, smul_zero, neg_zero]
      have hBxy : B (α • e + nx) (β • e + ny) = B nx ny := by
        simp only [map_add, LinearMap.add_apply, he_left, he_right, zero_add, add_zero]
      rw [hBxy]
      exact Submodule.mem_map.mpr
        ⟨BN ⟨nx, hnx⟩ ⟨ny, hny⟩, BN.apply_mem_derivedSubmodule _ _, rfl⟩
  · rw [LinearMap.derivedSubmodule_le_iff]
    intro x y
    have hmemP2 : B x.1 y.1 ∈ NonAssocAlgebra.squareSubmodule F P :=
      prop_derived_in_square hB hD (B.apply_mem_derivedSubmodule x.1 y.1)
    have hmemN : B x.1 y.1 ∈ nilIdealSubmodule F P := hNid.2 x.1 y.1 y.2
    have hmap := mem_nilSquare_of_mem_nil_and_square hB hD hmemN hmemP2
    rcases Submodule.mem_map.mp hmap with ⟨u, hu, hu_eq⟩
    have hux : u = BN x y := Subtype.ext hu_eq
    rwa [← hux]

/-- In a Dedekind Poisson algebra `(P, B)`, `[P, P]` is contained in the image of `N^2` inside
`P`. -/
theorem derivedSubmodule_le_nilSquare_map {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule ≤
      (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
        (SMulMemClass.subtype (nilSubalgebra F P)) := by
  have ⟨_, hEq, hle⟩ := prop_derived_in_N2 hB hD
  rw [← hEq]
  exact Submodule.map_mono hle

/-- If `(P, B)` is Dedekind and `N^2 = 0`, then `[P, P] = 0`. -/
theorem cor_N2_zero_lie_zero {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson)
    (hN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥) :
    B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0 := by
  have hbot : B.derivedSubmodule = ⊥ := by
    have h := derivedSubmodule_le_nilSquare_map hB hD
    rw [hN2, Submodule.map_bot] at h
    exact le_bot_iff.mp h
  exact ⟨hbot, LinearMap.derivedSubmodule_eq_bot_iff.mp hbot⟩

/-- If `N^2 = F c ≠ 0`, then `F c ⊆ ζ(P(+,[,]))`. -/
theorem lemma_c_central {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {c : nilSubalgebra F P} (hc0 : c ≠ 0)
    (hcN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {c}) :
    Submodule.span F ({(c : P)} : Set P) ≤ B.lieCenter ∧ (c : P) ∈ B.lieCenter := by
  have hex : ∃ a : nilSubalgebra F P, a * a ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have hbot : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = ⊥ := by
      rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      rw [Submodule.mem_bot]
      exact Subtype.ext
        (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD (congrArg Subtype.val (hnot x)) y.2)
    rw [hbot] at hcN2
    have hc_mem : c ∈ (⊥ : Submodule F (nilSubalgebra F P)) :=
      hcN2 ▸ Submodule.subset_span (Set.mem_singleton c)
    exact hc0 ((Submodule.mem_bot F).mp hc_mem)
  rcases hex with ⟨a, ha2⟩
  have ha2_mem : a * a ∈ Submodule.span F ({c} : Set (nilSubalgebra F P)) :=
    hcN2 ▸ NonAssocAlgebra.mul_mem_squareSubmodule a a
  rcases Submodule.mem_span_singleton.mp ha2_mem with ⟨μ, hμ⟩
  have hμ0 : μ ≠ 0 := by
    intro h
    rw [h, zero_smul] at hμ
    exact ha2 hμ.symm
  have hc_ann : c ∈ NonAssocAlgebra.annihilator F (nilSubalgebra F P) := by
    have hc_mem := hcN2 ▸ (lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2).1
    have hsp := (lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2).2
    have hc_in : c ∈ Submodule.span F ({a * a} : Set (nilSubalgebra F P)) :=
      hc_mem ▸ Submodule.subset_span (Set.mem_singleton c)
    rcases Submodule.mem_span_singleton.mp hc_in with ⟨ν, hν⟩
    rw [← hν]
    exact (NonAssocAlgebra.annihilator F (nilSubalgebra F P)).smul_mem ν hsp
  have hc_cent : (c : P) ∈ B.lieCenter := by
    intro x
    have hBax : B (a : P) x ∈ (NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P)).map
        (SMulMemClass.subtype (nilSubalgebra F P)) :=
      derivedSubmodule_le_nilSquare_map hB hD (B.apply_mem_derivedSubmodule (a : P) x)
    rw [hcN2, Submodule.map_span, Set.image_singleton] at hBax
    rcases Submodule.mem_span_singleton.mp hBax with ⟨ν, hν⟩
    have hc_sub : (SMulMemClass.subtype (nilSubalgebra F P)) c = (c : P) := rfl
    rw [hc_sub] at hν
    have haBax : (a : P) * B (a : P) x = 0 := by
      rw [← hν, mul_smul_comm]
      have hac : (a : P) * (c : P) = 0 :=
        congrArg Subtype.val (NonAssocAlgebra.mem_annihilator_iff.mp hc_ann a).2
      rw [hac, smul_zero]
    have hμP : μ • (c : P) = (a : P) * (a : P) := congrArg Subtype.val hμ
    have hμBcx : μ • B (c : P) x = 0 := by
      calc
        μ • B (c : P) x = B (μ • (c : P)) x := by rw [map_smul, LinearMap.smul_apply]
        _ = B ((a : P) * (a : P)) x := by rw [hμP]
        _ = (2 : ℕ) • ((a : P) * B (a : P) x) := hB.apply_mul_self_left (a : P) x
        _ = 0 := by rw [haBax, smul_zero]
    exact (smul_eq_zero.mp hμBcx).resolve_left hμ0
  refine ⟨?_, hc_cent⟩
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact hc_cent

/-- If `N^2 = F c ≠ 0`, then `Ann(N) ⊆ ζ(P(+,[,]))`. -/
theorem lemma_ann_central {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {c : nilSubalgebra F P} (hc0 : c ≠ 0)
    (hcN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {c})
    {z : P} (hz : z ∈ nilAnnihilatorSubmodule F P) : z ∈ B.lieCenter := by
  have hz_mem := mem_nilAnnihilatorSubmodule_iff.mp hz
  have hz2 : z * z = 0 := hz_mem.2 z hz_mem.1
  by_cases hzc : z ∈ Submodule.span F ({(c : P)} : Set P)
  · exact (lemma_c_central hB hD hc0 hcN2).1 hzc
  · intro x
    have hadj : B.poissonAdjoin {z} = Submodule.span F ({z} : Set P) := by
      rw [hB.poissonAdjoin_singleton_eq_span_principalPow z]
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        rintro w ⟨k, hk, rfl⟩
        rcases eq_or_lt_of_le hk with rfl | hgt
        · exact Submodule.subset_span (Set.mem_singleton z)
        · have hk2 : NonAssocAlgebra.principalPow z k = 0 := by
            have hk_ge2 : 2 ≤ k := by omega
            clear hk hgt
            induction k, hk_ge2 using Nat.le_induction with
            | base => rw [NonAssocAlgebra.principalPow_succ z le_rfl,
                NonAssocAlgebra.principalPow_one, hz2]
            | succ m hm ih =>
              rw [NonAssocAlgebra.principalPow_succ z (by omega), ih, zero_mul]
          rw [hk2]
          exact zero_mem _
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨1, le_rfl, rfl⟩
    have hid : B.IsNonUnitalPoissonIdeal (Submodule.span F ({z} : Set P)) := by
      rw [← hadj]
      exact (lemma_cyclic_criterion B).mp hD z
    have hBzx_z : B z x ∈ Submodule.span F ({z} : Set P) := by
      rw [hB.skew z x]
      exact (Submodule.span F {z}).neg_mem (hid.2 x z (Submodule.subset_span (Set.mem_singleton z)))
    have hBzx_c : B z x ∈ Submodule.span F ({(c : P)} : Set P) := by
      have h := derivedSubmodule_le_nilSquare_map hB hD (B.apply_mem_derivedSubmodule z x)
      rwa [hcN2, Submodule.map_span, Set.image_singleton] at h
    rcases Submodule.mem_span_singleton.mp hBzx_z with ⟨α, hα⟩
    rcases Submodule.mem_span_singleton.mp hBzx_c with ⟨β, hβ⟩
    by_cases hα0 : α = 0
    · rw [← hα, hα0, zero_smul]
    · exfalso
      apply hzc
      refine Submodule.mem_span_singleton.mpr ⟨α⁻¹ * β, ?_⟩
      rw [mul_smul, hβ, ← hα, inv_smul_smul₀ hα0]

private theorem canonical_submodules_exists {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    {c : nilSubalgebra F P} (hc0 : c ≠ 0)
    (hcN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {c}) :
    ∃ V Z : Submodule F P,
      V ≤ nilIdealSubmodule F P ∧ Z ≤ nilIdealSubmodule F P ∧
      Z ⊓ Submodule.span F {(c : P)} = ⊥ ∧
      Z ⊔ Submodule.span F {(c : P)} = nilAnnihilatorSubmodule F P ∧
      V ⊓ (Z ⊔ Submodule.span F {(c : P)}) = ⊥ ∧
      V ⊔ (Z ⊔ Submodule.span F {(c : P)}) = nilIdealSubmodule F P ∧
      Nontrivial V := by
  let N := nilSubalgebra F P
  have hc_sq : c ∈ NonAssocAlgebra.squareSubmodule F N :=
    hcN2 ▸ Submodule.subset_span (Set.mem_singleton c)
  have hc_ann : c ∈ NonAssocAlgebra.annihilator F N := by
    have hex : ∃ a : N, a * a ≠ 0 := by
      by_contra hnot
      push Not at hnot
      have hbot : NonAssocAlgebra.squareSubmodule F N = ⊥ := by
        rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
        intro x _ y _
        rw [Submodule.mem_bot]
        exact Subtype.ext (lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD
          (congrArg Subtype.val (hnot x)) y.2)
      rw [hbot] at hcN2
      exact hc0 ((Submodule.mem_bot F).mp (hcN2 ▸ Submodule.subset_span (Set.mem_singleton c)))
    rcases hex with ⟨a, ha2⟩
    have ⟨hspan, hann⟩ := lemma_square_nilSubalgebra_eq_span_of_mul_self_ne_zero hB hD ha2
    have hcin : c ∈ Submodule.span F ({a * a} : Set N) := hspan ▸ hc_sq
    rcases Submodule.mem_span_singleton.mp hcin with ⟨r, hr⟩
    rw [← hr]
    exact (NonAssocAlgebra.annihilator F N).smul_mem r hann
  let AnnN : Submodule F N := NonAssocAlgebra.annihilator F N
  let spanC : Submodule F AnnN := (Submodule.span F ({c} : Set N)).comap AnnN.subtype
  obtain ⟨Z0, hZ0_compl⟩ := Submodule.exists_isCompl spanC
  have hZ0' := hZ0_compl.symm
  let ZN : Submodule F N := Z0.map AnnN.subtype
  have hZ_compl : ZN ⊓ Submodule.span F ({c} : Set N) = ⊥ ∧
      ZN ⊔ Submodule.span F ({c} : Set N) = AnnN := by
    have hspan_le : Submodule.span F ({c} : Set N) ≤ AnnN := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact hc_ann
    refine ⟨?_, ?_⟩
    · rw [eq_bot_iff]
      intro w hw
      rcases Submodule.mem_inf.mp hw with ⟨hwZ, hwC⟩
      rcases Submodule.mem_map.mp hwZ with ⟨u, huZ0, rfl⟩
      have hu0 : u ∈ Z0 ⊓ spanC := ⟨huZ0, hwC⟩
      rw [hZ0'.disjoint.eq_bot, Submodule.mem_bot] at hu0
      simp [hu0]
    · refine le_antisymm (sup_le (Submodule.map_subtype_le _ _) hspan_le) fun w hw ↦ ?_
      have hw' : (⟨w, hw⟩ : AnnN) ∈ Z0 ⊔ spanC := hZ0'.codisjoint.eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hw' with ⟨u, hu, v, hv, huv⟩
      have hweq : w = u.1 + v.1 := congrArg Subtype.val huv.symm
      rw [hweq]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map.mpr ⟨u, hu, rfl⟩))
        (Submodule.mem_sup_right hv)
  obtain ⟨VN, hVN_compl⟩ := Submodule.exists_isCompl AnnN
  have hVN' := hVN_compl.symm
  let emb : N →ₗ[F] P := SMulMemClass.subtype N
  have hemb_inj : Function.Injective emb := Subtype.val_injective
  let V : Submodule F P := VN.map emb
  let Z : Submodule F P := ZN.map emb
  have hsp : Submodule.span F ({(c : P)} : Set P) = (Submodule.span F ({c} : Set N)).map emb := by
    rw [Submodule.map_span, Set.image_singleton]; rfl
  have hZ_P_inf : Z ⊓ Submodule.span F ({(c : P)} : Set P) = ⊥ := by
    rw [hsp, ← Submodule.map_inf _ hemb_inj, hZ_compl.1, Submodule.map_bot]
  have hZ_P_sup : Z ⊔ Submodule.span F ({(c : P)} : Set P) = nilAnnihilatorSubmodule F P := by
    rw [hsp, ← Submodule.map_sup, hZ_compl.2]; rfl
  have hV_P_inf : V ⊓ (Z ⊔ Submodule.span F ({(c : P)} : Set P)) = ⊥ := by
    rw [hZ_P_sup]; change VN.map emb ⊓ AnnN.map emb = ⊥
    rw [← Submodule.map_inf _ hemb_inj, hVN'.disjoint.eq_bot, Submodule.map_bot]
  have hV_P_sup : V ⊔ (Z ⊔ Submodule.span F ({(c : P)} : Set P)) = nilIdealSubmodule F P := by
    rw [hZ_P_sup]; change VN.map emb ⊔ AnnN.map emb = nilIdealSubmodule F P
    rw [← Submodule.map_sup, hVN'.codisjoint.eq_top, Submodule.map_top]
    ext x; simp only [LinearMap.mem_range]
    exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  have hV_nontriv : Nontrivial V := by
    rw [Submodule.nontrivial_iff_ne_bot]
    intro hVbot
    rw [hVbot, bot_sup_eq, hZ_P_sup] at hV_P_sup
    have hAnn_top : AnnN = ⊤ := by
      ext x; simp only [Submodule.mem_top, iff_true]
      have hx_in : (x : P) ∈ nilAnnihilatorSubmodule F P := hV_P_sup ▸ x.2
      have h := mem_nilAnnihilatorSubmodule_iff.mp hx_in
      rw [NonAssocAlgebra.mem_annihilator_iff]
      intro y
      exact ⟨Subtype.ext (h.2 y.1 y.2), Subtype.ext
        (by change (y : P) * (x : P) = 0; rw [mul_comm]; exact h.2 y.1 y.2)⟩
    have hbotN2 : NonAssocAlgebra.squareSubmodule F N = ⊥ := by
      rw [NonAssocAlgebra.squareSubmodule_def, eq_bot_iff, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      rw [(NonAssocAlgebra.mem_annihilator_iff.mp (hAnn_top ▸ Submodule.mem_top) y).1,
        Submodule.mem_bot]
    rw [hbotN2] at hcN2
    exact hc0 ((Submodule.mem_bot F).mp (hcN2 ▸ Submodule.subset_span (Set.mem_singleton c)))
  refine ⟨V, Z, ?_, ?_, hZ_P_inf, hZ_P_sup, hV_P_inf, hV_P_sup, hV_nontriv⟩
  · intro x hx; rcases Submodule.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2
  · intro x hx; rcases Submodule.mem_map.mp hx with ⟨u, _, rfl⟩; exact u.2

/-- **Canonical form**: if `(P, B)` is Dedekind and `N^2 = F c ≠ 0`, there exist vector subspaces
`V, Z ≤ N` (`N = V ⊕ Z ⊕ F c`, `Ann(N) = Z ⊕ F c`) and bilinear forms `β, ω : BilinForm F V` with
`β` symmetric and anisotropic (`β v v ≠ 0` for `v ≠ 0`) and `ω` alternating, realizing
`u * v = β u v • c`, `B u v = ω u v • c`, and `Z P = F c P = 0`, `[Z, P] = [c, P] = 0`. -/
theorem prop_canonical_form {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket)
    (hD : B.IsDedekindPoisson) {c : nilSubalgebra F P} (hc0 : c ≠ 0)
    (hcN2 : NonAssocAlgebra.squareSubmodule F (nilSubalgebra F P) = Submodule.span F {c}) :
    ∃ (V Z : Submodule F P) (β ω : LinearMap.BilinForm F V),
      V ≤ nilIdealSubmodule F P ∧ Z ≤ nilIdealSubmodule F P ∧
      Z ⊓ Submodule.span F {(c : P)} = ⊥ ∧
      Z ⊔ Submodule.span F {(c : P)} = nilAnnihilatorSubmodule F P ∧
      V ⊓ (Z ⊔ Submodule.span F {(c : P)}) = ⊥ ∧
      V ⊔ (Z ⊔ Submodule.span F {(c : P)}) = nilIdealSubmodule F P ∧
      Nontrivial V ∧
      β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧
      (∀ u v : V, (u : P) * (v : P) = β u v • (c : P) ∧ B (u : P) (v : P) = ω u v • (c : P)) ∧
      (∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0) ∧
      (∀ p : P, (c : P) * p = 0 ∧ B (c : P) p = 0) := by
  let N := nilSubalgebra F P
  rcases canonical_submodules_exists hB hD hc0 hcN2 with
    ⟨V, Z, hVN, hZN, hZ_P_inf, hZ_P_sup, hV_P_inf, hV_P_sup, hV_nontriv⟩
  have hcP0 : (c : P) ≠ 0 := Subtype.coe_ne_coe.mpr hc0
  let φ : Submodule.span F ({(c : P)} : Set P) ≃ₗ[F] F :=
    (LinearEquiv.toSpanNonzeroSingleton F P (c : P) hcP0).symm
  have hmul_mem : ∀ u v : V, (u : P) * (v : P) ∈ Submodule.span F ({(c : P)} : Set P) := by
    intro u v
    have huN : (u : P) ∈ nilIdealSubmodule F P := hVN u.2
    have hvN : (v : P) ∈ nilIdealSubmodule F P := hVN v.2
    have huvN : (⟨(u : P), huN⟩ : N) * ⟨(v : P), hvN⟩ ∈ NonAssocAlgebra.squareSubmodule F N :=
      NonAssocAlgebra.mul_mem_squareSubmodule _ _
    rw [hcN2] at huvN
    rcases Submodule.mem_span_singleton.mp huvN with ⟨r, hr⟩
    exact Submodule.mem_span_singleton.mpr ⟨r, congrArg Subtype.val hr⟩
  have hbr_mem : ∀ u v : V, B (u : P) (v : P) ∈ Submodule.span F ({(c : P)} : Set P) := by
    intro u v
    have h := derivedSubmodule_le_nilSquare_map hB hD (B.apply_mem_derivedSubmodule (u : P) (v : P))
    rwa [hcN2, Submodule.map_span, Set.image_singleton] at h
  let β : LinearMap.BilinForm F V :=
    LinearMap.mk₂ F (fun u v ↦ φ ⟨(u : P) * (v : P), hmul_mem u v⟩)
      (fun u₁ u₂ v ↦ by
        simp only [Submodule.coe_add, add_mul]
        exact map_add φ ⟨_, hmul_mem u₁ v⟩ ⟨_, hmul_mem u₂ v⟩)
      (fun r u v ↦ by
        simp only [SetLike.val_smul, smul_mul_assoc]
        exact map_smul φ r ⟨_, hmul_mem u v⟩)
      (fun u v₁ v₂ ↦ by
        simp only [Submodule.coe_add, mul_add]
        exact map_add φ ⟨_, hmul_mem u v₁⟩ ⟨_, hmul_mem u v₂⟩)
      (fun r u v ↦ by
        simp only [SetLike.val_smul, mul_smul_comm]
        exact map_smul φ r ⟨_, hmul_mem u v⟩)
  let ω : LinearMap.BilinForm F V :=
    LinearMap.mk₂ F (fun u v ↦ φ ⟨B (u : P) (v : P), hbr_mem u v⟩)
      (fun u₁ u₂ v ↦ by
        simp only [Submodule.coe_add, map_add, LinearMap.add_apply]
        exact map_add φ ⟨_, hbr_mem u₁ v⟩ ⟨_, hbr_mem u₂ v⟩)
      (fun r u v ↦ by
        simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply]
        exact map_smul φ r ⟨_, hbr_mem u v⟩)
      (fun u v₁ v₂ ↦ by
        simp only [Submodule.coe_add, map_add]
        exact map_add φ ⟨_, hbr_mem u v₁⟩ ⟨_, hbr_mem u v₂⟩)
      (fun r u v ↦ by
        simp only [SetLike.val_smul, map_smul]
        exact map_smul φ r ⟨_, hbr_mem u v⟩)
  have hβ_symm : β.IsSymm := ⟨fun u v ↦ by
    change φ ⟨(u : P) * (v : P), _⟩ = φ ⟨(v : P) * (u : P), _⟩
    congr 2; exact mul_comm (u : P) (v : P)⟩
  have hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0 := by
    intro v hv0 hβ0
    have hv_sq : (v : P) * (v : P) = 0 := by
      have h := LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F P (c : P) hcP0
        ⟨(v : P) * (v : P), hmul_mem v v⟩
      change β v v • (c : P) = (v : P) * (v : P) at h
      rw [hβ0, zero_smul] at h; exact h.symm
    have hv_ann : (v : P) ∈ nilAnnihilatorSubmodule F P :=
      mem_nilAnnihilatorSubmodule_iff.mpr
        ⟨hVN v.2, fun _ hy ↦ lemma_mul_eq_zero_of_sq_eq_zero_mem_nil hB hD hv_sq hy⟩
    have hv_inf : (v : P) ∈ V ⊓ (Z ⊔ Submodule.span F ({(c : P)} : Set P)) :=
      ⟨v.2, hZ_P_sup ▸ hv_ann⟩
    rw [hV_P_inf, Submodule.mem_bot] at hv_inf
    exact hv0 (Subtype.ext hv_inf)
  have hω_alt : ω.IsAlt := fun v ↦ by
    change φ ⟨B (v : P) (v : P), _⟩ = 0
    simp only [hB.apply_self]; exact map_zero φ
  refine ⟨V, Z, β, ω, hVN, hZN, hZ_P_inf, hZ_P_sup, hV_P_inf, hV_P_sup, hV_nontriv,
    hβ_symm, hβ_aniso, hω_alt, ?_, ?_, ?_⟩
  · intro u v
    exact ⟨(LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F P (c : P) hcP0
        ⟨(u : P) * (v : P), hmul_mem u v⟩).symm,
      (LinearEquiv.toSpanNonzeroSingleton_symm_apply_smul F P (c : P) hcP0
        ⟨B (u : P) (v : P), hbr_mem u v⟩).symm⟩
  · intro z hz p
    have hz_ann : z ∈ nilAnnihilatorSubmodule F P := hZ_P_sup ▸ Submodule.mem_sup_left hz
    exact ⟨lemma_mul_eq_zero_of_mem_nilAnnihilator hB hD hz_ann p,
      lemma_ann_central hB hD hc0 hcN2 hz_ann p⟩
  · intro p
    have hc_ann_P : (c : P) ∈ nilAnnihilatorSubmodule F P :=
      hZ_P_sup ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
    exact ⟨lemma_mul_eq_zero_of_mem_nilAnnihilator hB hD hc_ann_P p,
      (lemma_c_central hB hD hc0 hcN2).2 p⟩

end SectionFive

end Papers.arxiv_2609_13767

end
