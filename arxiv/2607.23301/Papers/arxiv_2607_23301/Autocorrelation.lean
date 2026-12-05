module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anwita Bhowmik, Salvatore Tringali, "On the
   automorphisms of numerical power monoids", arXiv:2607.23301,
   https://arxiv.org/abs/2607.23301. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23301.PullbackRigidity
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Set.Card

/-!
# Left Autocorrelation and Invariance Under Isomorphisms with Pullbacks

This module formalizes the second part of Section 2.2 of Bhowmik and Tringali (`arXiv:2607.23301`),
introducing the left $h$-autocorrelation function $\nu_h$ on finitary power semigroups and
establishing its invariance under reduced finitary power monoid isomorphisms:

1. **Left $h$-autocorrelation** (Definition 2.5): Given a magma (in particular, a semigroup) $H$
   and $h \in H$, the left $h$-autocorrelation
   $\nu_h : \mathcal{P}_{\mathrm{fin}}(H) \to \mathbb{N}$ is defined by
   $\nu_h(A) = |\{a \in A : ha \in A\}|$, together with its additive counterpart
   $\nu_h(A) = |\{a \in A : h + a \in A\}|$.
2. **Intersection formula** (Lemma 2.6): In a monoid $H$, if $h \in H$ is left-cancellative
   (`IsLeftRegular h`), then $\nu_h(A) = |A \cap hA|$ for all $A \in \mathcal{P}_{\mathrm{fin}}(H)$.
3. **Pullback invariance of autocorrelation** (Proposition 2.7): If $H$ and $K$ are cancellative
   monoids and $H$ contains an element of infinite order, then every isomorphism
   $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$ with pullback
   $g = \mathrm{pullback}(f)$ satisfies $\nu_{g(h)}(f(A)) = \nu_h(A)$ for all $h \in H$ and
   $A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$.
4. **Trivial-pullback autocorrelation invariance** (Corollary 2.8, repaired): If $H$ is a
   cancellative monoid containing an element of infinite order and
   $f \in \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 1}(H))$ satisfies
   $\mathrm{pullback}(f) = \mathrm{id}_H$, then $\nu_h(f(A)) = \nu_h(A)$ for all $h \in H$ and
   $A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$.

## Main declarations

- `Papers.arxiv_2607_23301.autocorrelation`,
  `Papers.arxiv_2607_23301.addAutocorrelation`: left $h$-autocorrelation
  $\nu_h(A) = |\{a \in A : ha \in A\}|$ and its additive counterpart, with unfolding lemmas
  `autocorrelation_def` / `addAutocorrelation_def` and `@[simp]` lemmas
  `autocorrelation_toFinPowerSemigroup` / `addAutocorrelation_toFinAddPowerSemigroup` and
  `autocorrelation_one` / `addAutocorrelation_zero`.
- `Papers.arxiv_2607_23301.autocorrelation_eq_ncard_inter`,
  `Papers.arxiv_2607_23301.addAutocorrelation_eq_ncard_inter`: intersection identity
  $\nu_h(A) = |A \cap hA|$ for left-regular $h$.
- `Papers.arxiv_2607_23301.autocorrelation_pullback_apply`,
  `Papers.arxiv_2607_23301.addAutocorrelation_addPullback_apply`: invariance
  $\nu_{g(h)}(f(A)) = \nu_h(A)$ under isomorphisms between reduced finitary power monoids when
  $H$ contains an element of infinite order.
- `Papers.arxiv_2607_23301.autocorrelation_apply_of_pullback_eq_id`,
  `Papers.arxiv_2607_23301.addAutocorrelation_apply_of_addPullback_eq_id`: repaired Corollary 2.8
  for automorphisms with trivial pullback.
- `Papers.arxiv_2607_23301.exists_ne_refl_addAut_trivial_addPullback_zmod2_prod`: existence of a
  nontrivial automorphism $f \neq \mathrm{id}$ of
  $\mathcal{P}_{\mathrm{fin}, 0}((\mathbb{Z}/2\mathbb{Z})^2)$ with trivial pullback on the finite
  Klein four-group $(\mathbb{Z}/2\mathbb{Z})^2$.

## Source correspondence

- Source file: `sec_02.tex` (Section 2.2, lines 207–286)
  - `\label{def:h-adic-valuation}` (Definition 2.5): `autocorrelation`, `addAutocorrelation`,
    `autocorrelation_def`, `addAutocorrelation_def`, `autocorrelation_toFinPowerSemigroup`,
    `addAutocorrelation_toFinAddPowerSemigroup`, `autocorrelation_one`,
    `addAutocorrelation_zero`.
  - `\label{lem:formula-for-correlation}` (Lemma 2.6): `autocorrelation_eq_ncard_inter`,
    `addAutocorrelation_eq_ncard_inter`.
  - `\label{prop:h-valuation-is-preserved}` (Proposition 2.7): `autocorrelation_pullback_apply`,
    `addAutocorrelation_addPullback_apply`.
  - `\label{nu-preserves}` (Corollary 2.8): `autocorrelation_apply_of_pullback_eq_id`,
    `addAutocorrelation_apply_of_addPullback_eq_id`.

## Formalization Notes

- In `sec_02.tex:283-286`, Corollary 2.8
  is deduced directly from Proposition 2.7 (`sec_02.tex:249-258`) while inadvertently omitting
  Proposition 2.7's hypothesis that $H$ contains an element of infinite order (which enters
  Proposition 2.7's proof via Rago's cardinal lemma). We restore `∃ a : H, ¬ IsOfFinOrder a` in
  `autocorrelation_apply_of_pullback_eq_id` and `addAutocorrelation_apply_of_addPullback_eq_id`.
  On the finite Klein four-group $V_4 = (\mathbb{Z}/2\mathbb{Z})^2$, where every element has
  finite order, we also construct an explicit non-identity automorphism $f \neq \mathrm{id}$ of
  $\mathcal{P}_{\mathrm{fin}, 0}(V_4)$ with trivial pullback (`addPullback f = Equiv.refl V_4`)
  by swapping $\{0, (1, 0), (0, 1)\}$ and $\{0, (1, 0), (1, 1)\}$ (note that
  $\mathrm{univ} = \{0, (1, 0)\} + \{0, (0, 1)\}$ forces every automorphism with trivial pullback
  on $V_4$ to fix $\mathrm{univ}$ and permute only the three $3$-element subsets, so $\nu_h$ still
  happens to be preserved on $V_4$ itself).
-/

@[expose] public section

namespace Papers.arxiv_2607_23301

open scoped Pointwise
open ReducedFinPowerMonoid

section Autocorrelation

/-- **Definition 2.5**: Given a magma (in particular, a semigroup)
$H$ and an element $h \in H$, the (left) *$h$-autocorrelation* on $\mathcal{P}_{\mathrm{fin}}(H)$
is the function $\nu_h : \mathcal{P}_{\mathrm{fin}}(H) \to \mathbb{N}$ defined by
$\nu_h(A) = |\{a \in A : ha \in A\}|$. -/
@[to_additive addAutocorrelation
/-- Additive counterpart of `autocorrelation`: given an additive
magma $H$ and $h \in H$, the (left) *$h$-autocorrelation* on $\mathcal{P}_{\mathrm{fin}}(H)$ is
$\nu_h(A) = |\{a \in A : h + a \in A\}|$. -/]
noncomputable def autocorrelation {H : Type*} [Mul H] (h : H) (A : FinPowerSemigroup H) : ℕ :=
  {a ∈ (A : Set H) | h * a ∈ (A : Set H)}.ncard

/-- Definitional unfolding of `autocorrelation`. -/
@[to_additive addAutocorrelation_def
/-- Definitional unfolding of `addAutocorrelation`. -/]
lemma autocorrelation_def {H : Type*} [Mul H] (h : H) (A : FinPowerSemigroup H) :
    autocorrelation h A = {a ∈ (A : Set H) | h * a ∈ (A : Set H)}.ncard :=
  rfl

/-- Simplification of `autocorrelation` on `ReducedFinPowerMonoid.toFinPowerSemigroup`. -/
@[to_additive (attr := simp) addAutocorrelation_toFinAddPowerSemigroup
/-- Simplification of `addAutocorrelation` on
`ReducedFinAddPowerMonoid.toFinAddPowerSemigroup`. -/]
lemma autocorrelation_toFinPowerSemigroup {H : Type*} [MulOneClass H] (h : H)
    (A : ReducedFinPowerMonoid H) :
    autocorrelation h A.toFinPowerSemigroup = {a ∈ (A : Set H) | h * a ∈ (A : Set H)}.ncard :=
  rfl

/-- For the identity element $1 \in H$, $\nu_1(A) = |A|$ for every
$A \in \mathcal{P}_{\mathrm{fin}}(H)$. -/
@[to_additive (attr := simp) addAutocorrelation_zero
/-- For the zero element $0 \in H$, $\nu_0(A) = |A|$ for every
$A \in \mathcal{P}_{\mathrm{fin}}(H)$. -/]
lemma autocorrelation_one {H : Type*} [MulOneClass H] (A : FinPowerSemigroup H) :
    autocorrelation (1 : H) A = (A : Set H).ncard := by
  simp [autocorrelation_def]

/-- **Lemma 2.6**: If $H$ is a monoid and $h \in H$ is
left-cancellative (`IsLeftRegular h`), then $\nu_h(A) = |A \cap hA|$ for every
$A \in \mathcal{P}_{\mathrm{fin}}(H)$. -/
@[to_additive addAutocorrelation_eq_ncard_inter
/-- Additive counterpart of `autocorrelation_eq_ncard_inter`: if $H$ is an additive monoid and
$h \in H$ is
left-cancellative (`IsAddLeftRegular h`), then $\nu_h(A) = |A \cap (h + A)|$ for every
$A \in \mathcal{P}_{\mathrm{fin}}(H)$. -/]
theorem autocorrelation_eq_ncard_inter {H : Type*} [Monoid H] {h : H} (hh : IsLeftRegular h)
    (A : FinPowerSemigroup H) :
    autocorrelation h A = ((A : Set H) ∩ ((fun a ↦ h * a) '' (A : Set H))).ncard := by
  let X : Set H := {a ∈ (A : Set H) | h * a ∈ (A : Set H)}
  have hbij : Set.BijOn (fun a ↦ h * a) X ((A : Set H) ∩ ((fun a ↦ h * a) '' (A : Set H))) := by
    refine ⟨fun a ha ↦ ⟨ha.2, a, ha.1, rfl⟩, hh.injOn, ?_⟩
    rintro x ⟨hxA, a, haA, rfl⟩
    exact ⟨a, ⟨haA, hxA⟩, rfl⟩
  rw [autocorrelation_def, ← hbij.image_eq, hbij.injOn.ncard_image]

@[to_additive]
private lemma coe_pair_mul {M : Type*} [Monoid M] (h : M) (A : ReducedFinPowerMonoid M) :
    ((pair h * A : ReducedFinPowerMonoid M) : Set M) =
      (A : Set M) ∪ ((fun a ↦ h * a) '' (A : Set M)) := by
  ext z
  simp only [coe_mul, coe_pair, Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_union, Set.mem_image]
  constructor
  · rintro ⟨u, rfl | rfl, a, ha, rfl⟩
    exacts [Or.inl (by simpa using ha), Or.inr ⟨a, ha, rfl⟩]
  · rintro (hz | ⟨a, ha, rfl⟩)
    exacts [⟨1, Or.inl rfl, z, hz, one_mul z⟩, ⟨h, Or.inr rfl, a, ha, rfl⟩]

@[to_additive]
private lemma ncard_pair_mul_add_autocorrelation {M : Type*} [CancelMonoid M] (h : M)
    (A : ReducedFinPowerMonoid M) :
    ((pair h * A : ReducedFinPowerMonoid M) : Set M).ncard +
        autocorrelation h A.toFinPowerSemigroup = 2 * (A : Set M).ncard := by
  rw [coe_pair_mul, autocorrelation_eq_ncard_inter (mul_right_injective h)]
  have hunion := Set.ncard_union_add_ncard_inter (A : Set M) ((fun a ↦ h * a) '' (A : Set M))
    A.coe_finite (A.coe_finite.image _)
  have himg : ((fun a ↦ h * a) '' (A : Set M)).ncard = (A : Set M).ncard :=
    Set.ncard_image_of_injective _ (mul_right_injective h)
  change ((A : Set M) ∪ ((fun a ↦ h * a) '' (A : Set M))).ncard +
      ((A : Set M) ∩ ((fun a ↦ h * a) '' (A : Set M))).ncard = 2 * (A : Set M).ncard
  omega

/-- **Proposition 2.7**: Let $H$ and $K$ be cancellative
monoids, and assume that $H$ contains an element of infinite order. If $g = \mathrm{pullback}(f)$
is the pullback of an isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, then
$\nu_{g(h)}(f(A)) = \nu_h(A)$ for all $h \in H$ and $A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$. -/
@[to_additive addAutocorrelation_addPullback_apply
/-- Additive counterpart of `autocorrelation_pullback_apply`: if $H$ and $K$ are cancellative
additive monoids and
$H$ contains an element of infinite additive order, then for every additive isomorphism
$f : \mathcal{P}_{\mathrm{fin}, 0}(H) \simeq^+ \mathcal{P}_{\mathrm{fin}, 0}(K)$ with pullback
$g = \mathrm{addPullback}(f)$, we have $\nu_{g(h)}(f(A)) = \nu_h(A)$ for all $h \in H$ and
$A \in \mathcal{P}_{\mathrm{fin}, 0}(H)$. -/]
theorem autocorrelation_pullback_apply {H K : Type*} [CancelMonoid H] [CancelMonoid K]
    (hinf : ∃ a : H, ¬ IsOfFinOrder a)
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    (h : H) (A : ReducedFinPowerMonoid H) :
    autocorrelation (pullback f h) (f A).toFinPowerSemigroup =
      autocorrelation h A.toFinPowerSemigroup := by
  have hH := ncard_pair_mul_add_autocorrelation h A
  have hK := ncard_pair_mul_add_autocorrelation (pullback f h) (f A)
  have hprod : pair (pullback f h) * f A = f (pair h * A) := by
    rw [← pullback_pair, ← map_mul]
  rw [hprod, ncard_apply_eq hinf f (pair h * A), ncard_apply_eq hinf f A] at hK
  omega

/-- **Corollary 2.8** (`\label{nu-preserves}`, repaired statement): If $H$ is a cancellative
monoid containing an element of infinite order and
$f \in \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 1}(H))$ has trivial pullback
$\mathrm{pullback}(f) = \mathrm{id}_H$, then $\nu_h(f(A)) = \nu_h(A)$ for all $h \in H$ and
$A \in \mathcal{P}_{\mathrm{fin}, 1}(H)$. -/
@[to_additive addAutocorrelation_apply_of_addPullback_eq_id
/-- Additive counterpart of `autocorrelation_apply_of_pullback_eq_id`:
if $H$ is a cancellative additive monoid containing an element of infinite additive order and
$f \in \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(H))$ has trivial additive pullback, then
$\nu_h(f(A)) = \nu_h(A)$ for all $h \in H$ and $A \in \mathcal{P}_{\mathrm{fin}, 0}(H)$. -/]
theorem autocorrelation_apply_of_pullback_eq_id {H : Type*} [CancelMonoid H]
    (hinf : ∃ a : H, ¬ IsOfFinOrder a) (f : MulAut (ReducedFinPowerMonoid H))
    (hf : pullback f = Equiv.refl H) (h : H) (A : ReducedFinPowerMonoid H) :
    autocorrelation h (f A).toFinPowerSemigroup = autocorrelation h A.toFinPowerSemigroup := by
  simpa [hf] using autocorrelation_pullback_apply hinf f h A

end Autocorrelation

section KleinFourGroupExample

private abbrev V4 := ZMod 2 × ZMod 2

private lemma v4_cases (x : V4) :
    x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  revert x; decide

private def v4Univ : ReducedFinAddPowerMonoid V4 :=
  ⟨(Finset.univ : Finset V4), Finset.finite_toSet _, by decide⟩

private def v4SetT1 : ReducedFinAddPowerMonoid V4 :=
  ⟨(({0, (1, 0), (0, 1)} : Finset V4) : Set V4), Finset.finite_toSet _, by decide⟩

private def v4SetT2 : ReducedFinAddPowerMonoid V4 :=
  ⟨(({0, (1, 0), (1, 1)} : Finset V4) : Set V4), Finset.finite_toSet _, by decide⟩

@[simp] private lemma mem_v4Univ (x : V4) : x ∈ v4Univ := Finset.mem_univ x

@[simp] private lemma mem_v4SetT1 (x : V4) :
    x ∈ v4SetT1 ↔ x ∈ ({0, (1, 0), (0, 1)} : Finset V4) := Iff.rfl

@[simp] private lemma mem_v4SetT2 (x : V4) :
    x ∈ v4SetT2 ↔ x ∈ ({0, (1, 0), (1, 1)} : Finset V4) := Iff.rfl

private lemma v4SetT1_ne_v4SetT2 : v4SetT1 ≠ v4SetT2 := by
  intro h
  have hmem : ((0, 1) : V4) ∈ v4SetT2 := h ▸ (by simp : ((0, 1) : V4) ∈ v4SetT1)
  simp at hmem

private lemma zero_ne_v4SetT1 : (0 : ReducedFinAddPowerMonoid V4) ≠ v4SetT1 := by
  intro h
  have hmem : ((1, 0) : V4) ∈ (0 : ReducedFinAddPowerMonoid V4) :=
    h.symm ▸ (by simp : ((1, 0) : V4) ∈ v4SetT1)
  simp at hmem

private lemma zero_ne_v4SetT2 : (0 : ReducedFinAddPowerMonoid V4) ≠ v4SetT2 := by
  intro h
  have hmem : ((1, 0) : V4) ∈ (0 : ReducedFinAddPowerMonoid V4) :=
    h.symm ▸ (by simp : ((1, 0) : V4) ∈ v4SetT2)
  simp at hmem

private lemma v4SetT1_add_eq_univ {X : ReducedFinAddPowerMonoid V4} (hX : X ≠ 0) :
    v4SetT1 + X = v4Univ := by
  obtain ⟨x, hxX, hx0⟩ : ∃ x ∈ X, x ≠ (0 : V4) := by
    by_contra! hall; apply hX; ext z
    simp only [ReducedFinAddPowerMonoid.mem_zero_iff]
    exact ⟨hall z, fun hz ↦ hz ▸ X.zero_mem⟩
  apply le_antisymm (fun _ _ ↦ mem_v4Univ _)
  intro z _; rw [ReducedFinAddPowerMonoid.mem_add]
  rcases v4_cases x with rfl | rfl | rfl | rfl
  · exact False.elim (hx0 rfl)
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨0, by simp, (0, 1), hxX, by decide⟩
    · exact ⟨(1, 0), by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(1, 0), by simp, (0, 1), hxX, by decide⟩
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(0, 1), by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨0, by simp, (1, 0), hxX, by decide⟩
    · exact ⟨(0, 1), by simp, (1, 0), hxX, by decide⟩
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(1, 0), by simp, (1, 1), hxX, by decide⟩
    · exact ⟨(0, 1), by simp, (1, 1), hxX, by decide⟩
    · exact ⟨0, by simp, (1, 1), hxX, by decide⟩

private lemma v4SetT2_add_eq_univ {X : ReducedFinAddPowerMonoid V4} (hX : X ≠ 0) :
    v4SetT2 + X = v4Univ := by
  obtain ⟨x, hxX, hx0⟩ : ∃ x ∈ X, x ≠ (0 : V4) := by
    by_contra! hall; apply hX; ext z
    simp only [ReducedFinAddPowerMonoid.mem_zero_iff]
    exact ⟨hall z, fun hz ↦ hz ▸ X.zero_mem⟩
  apply le_antisymm (fun _ _ ↦ mem_v4Univ _)
  intro z _; rw [ReducedFinAddPowerMonoid.mem_add]
  rcases v4_cases x with rfl | rfl | rfl | rfl
  · exact False.elim (hx0 rfl)
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨0, by simp, (0, 1), hxX, by decide⟩
    · exact ⟨(1, 0), by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(1, 0), by simp, (0, 1), hxX, by decide⟩
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(1, 1), by simp, (1, 0), hxX, by decide⟩
    · exact ⟨0, by simp, (1, 0), hxX, by decide⟩
    · exact ⟨(1, 1), by simp, 0, X.zero_mem, by decide⟩
  · rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨(1, 0), by simp, (1, 1), hxX, by decide⟩
    · exact ⟨(1, 0), by simp, 0, X.zero_mem, by decide⟩
    · exact ⟨0, by simp, (1, 1), hxX, by decide⟩

private lemma v4_subset_T1_pair {X : ReducedFinAddPowerMonoid V4} (hX0 : X ≠ 0)
    (hXT1 : X ≠ v4SetT1) (hXsub : ∀ x ∈ X, x ∈ v4SetT1) :
    X = ReducedFinAddPowerMonoid.pair (1, 0) ∨ X = ReducedFinAddPowerMonoid.pair (0, 1) := by
  have h11 : ((1, 1) : V4) ∉ X := fun h ↦ by have hm := hXsub (1, 1) h; simp at hm
  by_cases h10 : ((1, 0) : V4) ∈ X
  · left; ext z; rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
    · refine ⟨fun h01 ↦ False.elim (hXT1 ?_), fun h ↦ by simp at h⟩
      ext w; rcases v4_cases w with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ h01⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ h10⟩
      · exact ⟨fun h ↦ False.elim (h11 h), fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ h10⟩
    · exact ⟨fun h ↦ False.elim (h11 h), fun h ↦ by simp at h⟩
  · right; ext z; rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      by_contra h01; apply hX0; ext w; rcases v4_cases w with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
      · exact ⟨fun h ↦ False.elim (h01 h), fun h ↦ by simp at h⟩
      · exact ⟨fun h ↦ False.elim (h10 h), fun h ↦ by simp at h⟩
      · exact ⟨fun h ↦ False.elim (h11 h), fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ False.elim (h10 h), fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ False.elim (h11 h), fun h ↦ by simp at h⟩

private lemma add_ne_v4SetT1 {X Y : ReducedFinAddPowerMonoid V4} (hX0 : X ≠ 0) (hY0 : Y ≠ 0)
    (hXT1 : X ≠ v4SetT1) (hYT1 : Y ≠ v4SetT1) : X + Y ≠ v4SetT1 := by
  intro hsum
  have hXsub : ∀ x ∈ X, x ∈ v4SetT1 := fun x hx ↦
    hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨x, hx, 0, Y.zero_mem, add_zero x⟩
  have hYsub : ∀ y ∈ Y, y ∈ v4SetT1 := fun y hy ↦
    hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨0, X.zero_mem, y, hy, zero_add y⟩
  rcases v4_subset_T1_pair hX0 hXT1 hXsub with rfl | rfl <;>
    rcases v4_subset_T1_pair hY0 hYT1 hYsub with rfl | rfl
  · have hmem : ((0, 1) : V4) ∈ ReducedFinAddPowerMonoid.pair ((1, 0) : V4) +
        ReducedFinAddPowerMonoid.pair ((1, 0) : V4) :=
      hsum.symm ▸ (by simp : ((0, 1) : V4) ∈ v4SetT1)
    rw [ReducedFinAddPowerMonoid.mem_add] at hmem; rcases hmem with ⟨u, hu, v, hv, huv⟩
    simp only [ReducedFinAddPowerMonoid.mem_pair_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide
  · have hmem : ((1, 1) : V4) ∈ v4SetT1 :=
      hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨(1, 0), by simp, (0, 1), by simp, by decide⟩
    simp at hmem
  · have hmem : ((1, 1) : V4) ∈ v4SetT1 :=
      hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨(0, 1), by simp, (1, 0), by simp, by decide⟩
    simp at hmem
  · have hmem : ((1, 0) : V4) ∈ ReducedFinAddPowerMonoid.pair ((0, 1) : V4) +
        ReducedFinAddPowerMonoid.pair ((0, 1) : V4) :=
      hsum.symm ▸ (by simp : ((1, 0) : V4) ∈ v4SetT1)
    rw [ReducedFinAddPowerMonoid.mem_add] at hmem; rcases hmem with ⟨u, hu, v, hv, huv⟩
    simp only [ReducedFinAddPowerMonoid.mem_pair_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide

private lemma v4_subset_T2_pair {X : ReducedFinAddPowerMonoid V4} (hX0 : X ≠ 0)
    (hXT2 : X ≠ v4SetT2) (hXsub : ∀ x ∈ X, x ∈ v4SetT2) :
    X = ReducedFinAddPowerMonoid.pair (1, 0) ∨ X = ReducedFinAddPowerMonoid.pair (1, 1) := by
  have h01 : ((0, 1) : V4) ∉ X := fun h ↦ by have hm := hXsub (0, 1) h; simp at hm
  by_cases h10 : ((1, 0) : V4) ∈ X
  · left; ext z; rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
    · exact ⟨fun h ↦ False.elim (h01 h), fun h ↦ by simp at h⟩
    · exact ⟨fun _ ↦ by simp, fun _ ↦ h10⟩
    · refine ⟨fun h11 ↦ False.elim (hXT2 ?_), fun h ↦ by simp at h⟩
      ext w; rcases v4_cases w with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
      · exact ⟨fun h ↦ False.elim (h01 h), fun h ↦ by simp at h⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ h10⟩
      · exact ⟨fun _ ↦ by simp, fun _ ↦ h11⟩
  · right; ext z; rcases v4_cases z with rfl | rfl | rfl | rfl
    · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
    · exact ⟨fun h ↦ False.elim (h01 h), fun h ↦ by simp at h⟩
    · exact ⟨fun h ↦ False.elim (h10 h), fun h ↦ by simp at h⟩
    · refine ⟨fun _ ↦ by simp, fun _ ↦ ?_⟩
      by_contra h11; apply hX0; ext w; rcases v4_cases w with rfl | rfl | rfl | rfl
      · exact ⟨fun _ ↦ by simp, fun _ ↦ X.zero_mem⟩
      · exact ⟨fun h ↦ False.elim (h01 h), fun h ↦ by simp at h⟩
      · exact ⟨fun h ↦ False.elim (h10 h), fun h ↦ by simp at h⟩
      · exact ⟨fun h ↦ False.elim (h11 h), fun h ↦ by simp at h⟩

private lemma add_ne_v4SetT2 {X Y : ReducedFinAddPowerMonoid V4} (hX0 : X ≠ 0) (hY0 : Y ≠ 0)
    (hXT2 : X ≠ v4SetT2) (hYT2 : Y ≠ v4SetT2) : X + Y ≠ v4SetT2 := by
  intro hsum
  have hXsub : ∀ x ∈ X, x ∈ v4SetT2 := fun x hx ↦
    hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨x, hx, 0, Y.zero_mem, add_zero x⟩
  have hYsub : ∀ y ∈ Y, y ∈ v4SetT2 := fun y hy ↦
    hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨0, X.zero_mem, y, hy, zero_add y⟩
  rcases v4_subset_T2_pair hX0 hXT2 hXsub with rfl | rfl <;>
    rcases v4_subset_T2_pair hY0 hYT2 hYsub with rfl | rfl
  · have hmem : ((1, 1) : V4) ∈ ReducedFinAddPowerMonoid.pair ((1, 0) : V4) +
        ReducedFinAddPowerMonoid.pair ((1, 0) : V4) :=
      hsum.symm ▸ (by simp : ((1, 1) : V4) ∈ v4SetT2)
    rw [ReducedFinAddPowerMonoid.mem_add] at hmem; rcases hmem with ⟨u, hu, v, hv, huv⟩
    simp only [ReducedFinAddPowerMonoid.mem_pair_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide
  · have hmem : ((0, 1) : V4) ∈ v4SetT2 :=
      hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨(1, 0), by simp, (1, 1), by simp, by decide⟩
    simp at hmem
  · have hmem : ((0, 1) : V4) ∈ v4SetT2 :=
      hsum ▸ ReducedFinAddPowerMonoid.mem_add.mpr ⟨(1, 1), by simp, (1, 0), by simp, by decide⟩
    simp at hmem
  · have hmem : ((1, 0) : V4) ∈ ReducedFinAddPowerMonoid.pair ((1, 1) : V4) +
        ReducedFinAddPowerMonoid.pair ((1, 1) : V4) :=
      hsum.symm ▸ (by simp : ((1, 0) : V4) ∈ v4SetT2)
    rw [ReducedFinAddPowerMonoid.mem_add] at hmem; rcases hmem with ⟨u, hu, v, hv, huv⟩
    simp only [ReducedFinAddPowerMonoid.mem_pair_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> revert huv <;> decide

private noncomputable def v4SwapAut : AddAut (ReducedFinAddPowerMonoid V4) := by
  classical
  let σ : ReducedFinAddPowerMonoid V4 → ReducedFinAddPowerMonoid V4 := fun X ↦
    if X = v4SetT1 then v4SetT2 else if X = v4SetT2 then v4SetT1 else X
  have hinv : Function.Involutive σ := fun X ↦ by
    by_cases h1 : X = v4SetT1 <;> by_cases h2 : X = v4SetT2 <;>
      simp_all [σ, v4SetT1_ne_v4SetT2, v4SetT1_ne_v4SetT2.symm]
  have hzero : σ 0 = 0 := by
    simp [σ, zero_ne_v4SetT1, zero_ne_v4SetT2]
  have huniv : σ v4Univ = v4Univ := by
    have h1 : v4Univ ≠ v4SetT1 := fun h ↦ by
      have hm : ((1, 1) : V4) ∈ v4SetT1 := h ▸ mem_v4Univ (1, 1)
      simp at hm
    have h2 : v4Univ ≠ v4SetT2 := fun h ↦ by
      have hm : ((0, 1) : V4) ∈ v4SetT2 := h ▸ mem_v4Univ (0, 1)
      simp at hm
    simp [σ, h1, h2]
  refine
    { toFun := σ
      invFun := σ
      left_inv := hinv
      right_inv := hinv
      map_add' := fun X Y ↦ ?_ }
  by_cases hX0 : X = 0
  · subst hX0; rw [zero_add, hzero, zero_add]
  by_cases hY0 : Y = 0
  · subst hY0; rw [add_zero, hzero, add_zero]
  have hσX0 : σ X ≠ 0 := fun h ↦ hX0 (hinv.injective (h.trans hzero.symm))
  have hσY0 : σ Y ≠ 0 := fun h ↦ hY0 (hinv.injective (h.trans hzero.symm))
  by_cases hXT1 : X = v4SetT1
  · subst hXT1
    have hσT1 : σ v4SetT1 = v4SetT2 := by simp [σ]
    rw [v4SetT1_add_eq_univ hY0, huniv, hσT1, v4SetT2_add_eq_univ hσY0]
  by_cases hXT2 : X = v4SetT2
  · subst hXT2
    have hσT2 : σ v4SetT2 = v4SetT1 := by simp [σ, v4SetT1_ne_v4SetT2.symm]
    rw [v4SetT2_add_eq_univ hY0, huniv, hσT2, v4SetT1_add_eq_univ hσY0]
  by_cases hYT1 : Y = v4SetT1
  · subst hYT1
    have hσT1 : σ v4SetT1 = v4SetT2 := by simp [σ]
    rw [add_comm X v4SetT1, v4SetT1_add_eq_univ hX0, huniv, hσT1, add_comm (σ X) v4SetT2,
      v4SetT2_add_eq_univ hσX0]
  by_cases hYT2 : Y = v4SetT2
  · subst hYT2
    have hσT2 : σ v4SetT2 = v4SetT1 := by simp [σ, v4SetT1_ne_v4SetT2.symm]
    rw [add_comm X v4SetT2, v4SetT2_add_eq_univ hX0, huniv, hσT2, add_comm (σ X) v4SetT1,
      v4SetT1_add_eq_univ hσX0]
  have hσX : σ X = X := by simp [σ, hXT1, hXT2]
  have hσY : σ Y = Y := by simp [σ, hYT1, hYT2]
  rw [hσX, hσY]
  simp [σ, add_ne_v4SetT1 hX0 hY0 hXT1 hYT1, add_ne_v4SetT2 hX0 hY0 hXT2 hYT2]

/-- On the finite Klein four-group $V_4 = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$
(a `CancelAddCommMonoid` with no elements of infinite order), there exists a non-identity
additive automorphism $f \neq \mathrm{id}$ of $\mathcal{P}_{\mathrm{fin}, 0}(V_4)$ whose pullback
is trivial (`addPullback f = Equiv.refl V_4`), obtained by swapping $\{0, (1, 0), (0, 1)\}$ and
$\{0, (1, 0), (1, 1)\}$ while fixing all other elements. -/
theorem exists_ne_refl_addAut_trivial_addPullback_zmod2_prod :
    ∃ f : AddAut (ReducedFinAddPowerMonoid (ZMod 2 × ZMod 2)),
      f ≠ AddEquiv.refl (ReducedFinAddPowerMonoid (ZMod 2 × ZMod 2)) ∧
        addPullback f = Equiv.refl (ZMod 2 × ZMod 2) := by
  refine ⟨v4SwapAut, fun h ↦ v4SetT1_ne_v4SetT2.symm ?_, ?_⟩
  · have hv : v4SwapAut v4SetT1 = v4SetT1 := congrArg (fun e ↦ e v4SetT1) h
    have hswap : v4SwapAut v4SetT1 = v4SetT2 := by
      change (if v4SetT1 = v4SetT1 then v4SetT2 else _) = v4SetT2; simp
    exact hswap.symm.trans hv
  · refine Equiv.ext fun x ↦ ReducedFinAddPowerMonoid.pair_inj.mp ?_
    rw [← addPullback_pair, Equiv.refl_apply]
    have hp1 : ReducedFinAddPowerMonoid.pair x ≠ v4SetT1 := by
      intro hp
      have ha : ((1, 0) : V4) ∈ ReducedFinAddPowerMonoid.pair x := hp.symm ▸ (by simp)
      have hb : ((0, 1) : V4) ∈ ReducedFinAddPowerMonoid.pair x := hp.symm ▸ (by simp)
      rcases v4_cases x with rfl | rfl | rfl | rfl <;> simp at ha hb
    have hp2 : ReducedFinAddPowerMonoid.pair x ≠ v4SetT2 := by
      intro hp
      have ha : ((1, 0) : V4) ∈ ReducedFinAddPowerMonoid.pair x := hp.symm ▸ (by simp)
      have hc : ((1, 1) : V4) ∈ ReducedFinAddPowerMonoid.pair x := hp.symm ▸ (by simp)
      rcases v4_cases x with rfl | rfl | rfl | rfl <;> simp at ha hc
    change (if ReducedFinAddPowerMonoid.pair x = v4SetT1 then v4SetT2
      else if ReducedFinAddPowerMonoid.pair x = v4SetT2 then v4SetT1
      else ReducedFinAddPowerMonoid.pair x) = ReducedFinAddPowerMonoid.pair x
    simp [hp1, hp2]

end KleinFourGroupExample

end Papers.arxiv_2607_23301
