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

public import Papers.arxiv_2607_23301.NumericalMonoid

/-!
# Classification of Automorphisms of Numerical Power Monoids

This module formalizes Equation `equ:reversion-map` (Section 1), Theorem 1.1 (`thm:main`), and its
proof in Section 4 (`sec_04.tex`) of Bhowmik and Tringali
(`arXiv:2607.23301`):

1. **The reversion map**: For
   $X \in \mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$,
   $\mathrm{rev}(X) := \max(X) - X = \{\max(X) - x : x \in X\}$ defines an involutive non-trivial
   automorphism `reversionAddAut` of $\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$.
2. **Triviality for proper numerical monoids** (Section 4, first case): If $H \neq \mathbb{N}$
   is a numerical monoid, then $\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(H))$ is trivial
   (`Subsingleton`).
3. **Classification for $H = \mathbb{N}$** (Section 4, second case): Every automorphism of
   $\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$ is either the identity or `reversionAddAut`, so
   $\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N}))$ is cyclic of order two.
4. **Main Theorem** (`\label{thm:main}`, Theorem 1.1): Combined classification (`main_theorem`)
   for all numerical monoids $H$, together with an intended-domain instantiation on the proper
   numerical monoid $\langle 2, 3 \rangle$.

## Main declarations

- `Papers.arxiv_2607_23301.reversion`, `Papers.arxiv_2607_23301.reversionAddAut`: the
  reversion map $X \mapsto \max(X) - X$ on $\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$ and its
  bundled additive automorphism.
- `Papers.arxiv_2607_23301.addAut_eq_refl_of_ne_top`,
  `Papers.arxiv_2607_23301.subsingleton_addAut_of_ne_top`: triviality of
  $\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(H))$ for every proper numerical monoid
  $H \neq \mathbb{N}$.
- `Papers.arxiv_2607_23301.addAut_nat_eq_refl_or_reversion`,
  `Papers.arxiv_2607_23301.addAut_top_eq_refl_or_reversion`: classification of
  $\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})) = \{\mathrm{id}, \mathrm{rev}\}$.
- `Papers.arxiv_2607_23301.main_theorem`: Theorem 1.1.
- `Papers.arxiv_2607_23301.closure_two_three_isNumericalSemigroup`,
  `Papers.arxiv_2607_23301.closure_two_three_ne_top`,
  `Papers.arxiv_2607_23301.addAut_closure_two_three_eq_refl`: intended-domain instantiation on
  $\langle 2, 3 \rangle$.

## Source correspondence

- Source files: `sec_01.tex` (lines 56–73) and
  `sec_04.tex` (lines 3–19)
  - `\label{equ:reversion-map}` (Section 1, lines 57–63): `reversion`, `reversion_def`,
    `coe_reversion`, `mem_reversion_iff`, `rawNatMax_reversion`, `reversion_reversion`,
    `reversion_zero`, `reversion_pair`, `reversion_add`, `reversionAddAut`,
    `reversionAddAut_ne_refl`, `reversionAddAut_trans_self`.
  - `\label{thm:main}` (Theorem 1.1, lines 69–72) and Section 4 (`sec_04.tex:3-19`):
    `addAut_eq_refl_of_ne_top`, `subsingleton_addAut_of_ne_top`, `addAut_nat_eq_refl_or_reversion`,
    `addAut_top_eq_refl_or_reversion`, `main_theorem`.

## Formalization Notes

None (see `Papers/arxiv_2607_23301/Autocorrelation.lean` and `README.md#formalization-notes`
for Corollary 2.8 in Section 2.2).
-/

@[expose] public section

namespace Papers.arxiv_2607_23301

open scoped Pointwise
open ReducedFinAddPowerMonoid

section ReversionMap

/-- **Reversion map**: For
$X \in \mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$,
$\mathrm{rev}(X) := \max(X) - X = \{\max(X) - x : x \in X\}
\in \mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$. -/
noncomputable def reversion (X : ReducedFinAddPowerMonoid ℕ) : ReducedFinAddPowerMonoid ℕ :=
  ⟨(fun x ↦ rawNatMax X - x) '' (X : Set ℕ), X.coe_finite.image _,
    ⟨rawNatMax X, rawNatMax_mem X, Nat.sub_self _⟩⟩

/-- Definitional unfolding of `reversion`. -/
lemma reversion_def (X : ReducedFinAddPowerMonoid ℕ) :
    reversion X = ⟨(fun x ↦ rawNatMax X - x) '' (X : Set ℕ), X.coe_finite.image _,
      ⟨rawNatMax X, rawNatMax_mem X, Nat.sub_self _⟩⟩ := rfl

/-- Underlying set of `reversion X`. -/
@[simp]
lemma coe_reversion (X : ReducedFinAddPowerMonoid ℕ) :
    (reversion X : Set ℕ) = (fun x ↦ rawNatMax X - x) '' (X : Set ℕ) := rfl

/-- Membership characterization for `reversion X`. -/
lemma mem_reversion_iff {X : ReducedFinAddPowerMonoid ℕ} {y : ℕ} :
    y ∈ reversion X ↔ ∃ x ∈ X, rawNatMax X - x = y := Iff.rfl

/-- For $y \le \max(X)$, $y \in \mathrm{rev}(X)$ if and only if $\max(X) - y \in X$. -/
lemma mem_reversion_iff_sub_mem {X : ReducedFinAddPowerMonoid ℕ} {y : ℕ} (hy : y ≤ rawNatMax X) :
    y ∈ reversion X ↔ rawNatMax X - y ∈ X := by
  refine ⟨?_, fun hsub ↦ ⟨rawNatMax X - y, hsub, Nat.sub_sub_self hy⟩⟩
  rintro ⟨x, hx, rfl⟩
  have hle : x ≤ rawNatMax X := le_rawNatMax hx
  have hsub_eq : rawNatMax X - (rawNatMax X - x) = x := Nat.sub_sub_self hle
  rwa [hsub_eq]

/-- Reversion preserves the maximum element: $\max(\mathrm{rev}(X)) = \max(X)$. -/
@[simp]
lemma rawNatMax_reversion (X : ReducedFinAddPowerMonoid ℕ) :
    rawNatMax (reversion X) = rawNatMax X := by
  refine rawNatMax_eq_of_mem_of_forall_le ⟨0, X.zero_mem, Nat.sub_zero _⟩ ?_
  rintro _ ⟨x, _, rfl⟩
  exact Nat.sub_le _ _

/-- Reversion is an involution: $\mathrm{rev}(\mathrm{rev}(X)) = X$. -/
@[simp]
lemma reversion_reversion (X : ReducedFinAddPowerMonoid ℕ) :
    reversion (reversion X) = X := by
  ext z
  simp only [mem_reversion_iff, rawNatMax_reversion]
  refine ⟨?_, fun hz ↦ ⟨rawNatMax X - z, ⟨z, hz, rfl⟩, Nat.sub_sub_self (le_rawNatMax hz)⟩⟩
  rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  have hsub : rawNatMax X - (rawNatMax X - x) = x := Nat.sub_sub_self (le_rawNatMax hx)
  rwa [hsub]

/-- Reversion fixes $\{0\}$. -/
@[simp]
lemma reversion_zero : reversion (0 : ReducedFinAddPowerMonoid ℕ) = 0 := by
  ext z
  simp only [mem_reversion_iff, mem_zero_iff, rawNatMax_zero]
  exact ⟨fun ⟨x, hx, hsub⟩ ↦ by omega, fun hz ↦ ⟨0, rfl, by omega⟩⟩

/-- Reversion fixes every two-element set $\{0, x\}$. -/
@[simp]
lemma reversion_pair (x : ℕ) : reversion (pair x) = pair x := by
  ext z
  simp only [mem_reversion_iff, mem_pair_iff, rawNatMax_pair]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu0 | hux, rfl⟩
    · exact Or.inr (by rw [hu0, Nat.sub_zero])
    · exact Or.inl (by rw [hux, Nat.sub_self])
  · rintro (hz0 | hzx)
    · exact ⟨x, Or.inr rfl, by rw [hz0, Nat.sub_self]⟩
    · exact ⟨0, Or.inl rfl, by rw [hzx, Nat.sub_zero]⟩

/-- Reversion is additive: $\mathrm{rev}(X + Y) = \mathrm{rev}(X) + \mathrm{rev}(Y)$. -/
@[simp]
lemma reversion_add (X Y : ReducedFinAddPowerMonoid ℕ) :
    reversion (X + Y) = reversion X + reversion Y := by
  ext z
  simp only [mem_reversion_iff, mem_add, rawNatMax_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    have hxm : x ≤ rawNatMax X := le_rawNatMax hx
    have hym : y ≤ rawNatMax Y := le_rawNatMax hy
    refine ⟨rawNatMax X - x, ⟨x, hx, rfl⟩, rawNatMax Y - y, ⟨y, hy, rfl⟩, ?_⟩
    omega
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    have hxm : x ≤ rawNatMax X := le_rawNatMax hx
    have hym : y ≤ rawNatMax Y := le_rawNatMax hy
    refine ⟨x + y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    omega

/-- The reversion automorphism
$\mathrm{rev} \in \mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N}))$
(`sec_01.tex`, Eq. `\label{equ:reversion-map}`). -/
noncomputable def reversionAddAut : AddAut (ReducedFinAddPowerMonoid ℕ) where
  toFun := reversion
  invFun := reversion
  left_inv := reversion_reversion
  right_inv := reversion_reversion
  map_add' := reversion_add

/-- Evaluating `reversionAddAut` yields `reversion`. -/
@[simp]
lemma reversionAddAut_apply (X : ReducedFinAddPowerMonoid ℕ) :
    reversionAddAut X = reversion X := rfl

/-- `reversionAddAut` is self-inverse. -/
@[simp]
lemma reversionAddAut_symm : reversionAddAut.symm = reversionAddAut := rfl

/-- Composing `reversionAddAut` with itself gives the identity automorphism. -/
@[simp]
lemma reversionAddAut_trans_self :
    reversionAddAut.trans reversionAddAut = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) :=
  AddEquiv.ext reversion_reversion

private noncomputable def topPowerAddEquiv :
    ReducedFinAddPowerMonoid (⊤ : AddSubmonoid ℕ) ≃+ ReducedFinAddPowerMonoid ℕ :=
  ReducedFinAddPowerMonoid.congr AddSubmonoid.topEquiv

private noncomputable def natTripleSeed2 : ReducedFinAddPowerMonoid ℕ :=
  topPowerAddEquiv (tripleSeed ⊤ AddSubmonoid.isNumericalSemigroup_top 2
    (by rw [AddSubmonoid.numericalConductor_top]; exact Nat.zero_le 2))

private lemma mem_natTripleSeed2_iff {x : ℕ} :
    x ∈ natTripleSeed2 ↔ x = 0 ∨ x = 2 ∨ x = 3 := by
  simp only [natTripleSeed2, topPowerAddEquiv, ReducedFinAddPowerMonoid.mem_congr,
    mem_tripleSeed_iff, AddSubmonoid.topEquiv_apply, Subtype.ext_iff, ZeroMemClass.coe_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy0 | hy2 | hy3, hyx⟩
    · exact Or.inl (hyx.symm.trans hy0)
    · exact Or.inr (Or.inl (hyx.symm.trans hy2))
    · exact Or.inr (Or.inr (hyx.symm.trans hy3))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨⟨2, trivial⟩, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨⟨3, trivial⟩, Or.inr (Or.inr rfl), rfl⟩

private lemma rawNatMax_natTripleSeed2 : rawNatMax natTripleSeed2 = 3 := by
  refine rawNatMax_eq_of_mem_of_forall_le (mem_natTripleSeed2_iff.mpr (Or.inr (Or.inr rfl))) ?_
  intro x hx
  rcases mem_natTripleSeed2_iff.mp hx with rfl | rfl | rfl <;> omega

private lemma reversion_natTripleSeed2 :
    (reversion natTripleSeed2 : Set ℕ) = {0, 1, 3} := by
  ext z
  simp only [coe_reversion, rawNatMax_natTripleSeed2, Set.mem_image, SetLike.mem_coe,
    mem_natTripleSeed2_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨3, Or.inr (Or.inr rfl), rfl⟩
    · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
    · exact ⟨0, Or.inl rfl, rfl⟩

/-- `reversionAddAut` is a non-trivial automorphism of $\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$
(witnessed on $\{0, 2, 3\}$, which is mapped to $\{0, 1, 3\}$). -/
theorem reversionAddAut_ne_refl :
    reversionAddAut ≠ AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := by
  intro h
  have hA : reversion natTripleSeed2 = natTripleSeed2 := congrArg (fun e ↦ e natTripleSeed2) h
  have h1mem : (1 : ℕ) ∈ reversion natTripleSeed2 := by
    rw [← SetLike.mem_coe, reversion_natTripleSeed2]
    simp
  rw [hA, mem_natTripleSeed2_iff] at h1mem
  omega

end ReversionMap

section MainTheorem

/-- **Theorem 1.1 (proper numerical monoid case)** (`\label{thm:main}`, Section 4): If
$S \neq \mathbb{N}$ is a numerical monoid, then every automorphism of
$\mathcal{P}_{\mathrm{fin}, 0}(S)$ is the identity. -/
theorem addAut_eq_refl_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) (f : AddAut (ReducedFinAddPowerMonoid S)) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid S) := by
  apply eq_refl_of_fix_seed hS f
  by_contra hne_seed
  exact hne (eq_top_and_apply_tripleSeed_of_ne hS f (by omega) hne_seed).1

/-- For any proper numerical monoid $S \neq \mathbb{N}$,
$\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(S))$ is a subsingleton. -/
theorem subsingleton_addAut_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : Subsingleton (AddAut (ReducedFinAddPowerMonoid S)) :=
  ⟨fun f g ↦ (addAut_eq_refl_of_ne_top hS hne f).trans (addAut_eq_refl_of_ne_top hS hne g).symm⟩

/-- **Theorem 1.1 ($H = \mathbb{N}$ case)** (`\label{thm:main}`, Section 4): Every automorphism of
$\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N})$ is either the identity or `reversionAddAut`. -/
theorem addAut_nat_eq_refl_or_reversion (f : AddAut (ReducedFinAddPowerMonoid ℕ)) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) ∨ f = reversionAddAut := by
  let hTop := AddSubmonoid.isNumericalSemigroup_top
  let E₂ := tripleSeed ⊤ hTop ((⊤ : AddSubmonoid ℕ).numericalConductor + 2) (by omega)
  have hE₂ : E₂ = tripleSeed ⊤ hTop 2
      (by rw [AddSubmonoid.numericalConductor_top]; exact Nat.zero_le 2) := by
    ext y
    simp only [E₂, mem_tripleSeed_iff, AddSubmonoid.numericalConductor_top, zero_add]
  let f₀ : AddAut (ReducedFinAddPowerMonoid (⊤ : AddSubmonoid ℕ)) :=
    topPowerAddEquiv.trans (f.trans topPowerAddEquiv.symm)
  by_cases hfix : f₀ E₂ = E₂
  · left
    have hf₀ : f₀ = AddEquiv.refl _ := eq_refl_of_fix_seed hTop f₀ hfix
    refine AddEquiv.ext fun X ↦ ?_
    have hX := congrArg (fun e ↦ topPowerAddEquiv (e (topPowerAddEquiv.symm X))) hf₀
    simpa [f₀] using hX
  · right
    have himage := (eq_top_and_apply_tripleSeed_of_ne hTop f₀ (by omega) hfix).2
    have hfE₂ : (f natTripleSeed2 : Set ℕ) = {0, 1, 3} := by
      have h1 : f natTripleSeed2 = topPowerAddEquiv (f₀ E₂) := by
        simp [f₀, natTripleSeed2, ← hE₂]
      rw [h1]
      ext u
      simp only [topPowerAddEquiv, ReducedFinAddPowerMonoid.coe_congr, Set.mem_image,
        SetLike.mem_coe]
      change (∃ y ∈ (f₀ (tripleSeed ⊤ hTop ((⊤ : AddSubmonoid ℕ).numericalConductor + 2)
        (by omega)) : Set (⊤ : AddSubmonoid ℕ)), AddSubmonoid.topEquiv y = u) ↔
        u ∈ ({0, 1, 3} : Set ℕ)
      rw [himage]
      simp only [AddSubmonoid.topEquiv_apply, Set.mem_insert_iff, Set.mem_singleton_iff,
        Subtype.ext_iff, ZeroMemClass.coe_zero, AddSubmonoid.numericalConductor_top]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy0 | hy1 | hy3, hyu⟩
        · exact Or.inl (hyu.symm.trans hy0)
        · exact Or.inr (Or.inl (hyu.symm.trans hy1))
        · exact Or.inr (Or.inr (hyu.symm.trans hy3))
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, Or.inl rfl, rfl⟩
        · exact ⟨⟨1, trivial⟩, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨⟨3, trivial⟩, Or.inr (Or.inr rfl), rfl⟩
    let f' : AddAut (ReducedFinAddPowerMonoid ℕ) := f.trans reversionAddAut
    let f'₀ : AddAut (ReducedFinAddPowerMonoid (⊤ : AddSubmonoid ℕ)) :=
      topPowerAddEquiv.trans (f'.trans topPowerAddEquiv.symm)
    have hf'E₂ : f' natTripleSeed2 = natTripleSeed2 := by
      have heq : f natTripleSeed2 = reversion natTripleSeed2 :=
        SetLike.coe_injective (hfE₂.trans reversion_natTripleSeed2.symm)
      calc f' natTripleSeed2 = reversion (f natTripleSeed2) := rfl
        _ = reversion (reversion natTripleSeed2) := congrArg reversion heq
        _ = natTripleSeed2 := reversion_reversion _
    have hf'₀E₂ : f'₀ E₂ = E₂ := by
      apply topPowerAddEquiv.injective
      simpa [f'₀, f', natTripleSeed2, ← hE₂] using hf'E₂
    have hf'₀ : f'₀ = AddEquiv.refl _ := eq_refl_of_fix_seed hTop f'₀ hf'₀E₂
    have hf' : f' = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) := by
      refine AddEquiv.ext fun X ↦ ?_
      have hX := congrArg (fun e ↦ topPowerAddEquiv (e (topPowerAddEquiv.symm X))) hf'₀
      simpa [f'₀] using hX
    refine AddEquiv.ext fun X ↦ ?_
    have hX := congrArg (fun e ↦ reversionAddAut (e X)) hf'
    simpa [f'] using hX

/-- Transported classification on $\mathcal{P}_{\mathrm{fin}, 0}(\top)$ for the top submonoid
$\top \le \mathbb{N}$. -/
theorem addAut_top_eq_refl_or_reversion
    (f : AddAut (ReducedFinAddPowerMonoid (⊤ : AddSubmonoid ℕ))) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid (⊤ : AddSubmonoid ℕ)) ∨
      f = (ReducedFinAddPowerMonoid.congr AddSubmonoid.topEquiv).trans
        (reversionAddAut.trans (ReducedFinAddPowerMonoid.congr AddSubmonoid.topEquiv).symm) := by
  let g : AddAut (ReducedFinAddPowerMonoid ℕ) :=
    topPowerAddEquiv.symm.trans (f.trans topPowerAddEquiv)
  rcases addAut_nat_eq_refl_or_reversion g with hg | hg
  · left
    refine AddEquiv.ext fun X ↦ ?_
    have hX := congrArg (fun e ↦ topPowerAddEquiv.symm (e (topPowerAddEquiv X))) hg
    simpa [g] using hX
  · right
    refine AddEquiv.ext fun X ↦ ?_
    have hX := congrArg (fun e ↦ topPowerAddEquiv.symm (e (topPowerAddEquiv X))) hg
    have hX' : topPowerAddEquiv.symm (topPowerAddEquiv (f X)) =
        topPowerAddEquiv.symm (reversion (topPowerAddEquiv X)) := by
      simpa [g] using hX
    rw [AddEquiv.symm_apply_apply] at hX'
    exact hX'

/-- **Theorem 1.1** (`\label{thm:main}`, Bhowmik–Tringali): If $H$ is a numerical monoid, then
$\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(H))$ is trivial unless $H = \mathbb{N}$, in which case
$\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(\mathbb{N}))$ consists solely of the identity and the
non-trivial involutive reversion map `reversionAddAut`. -/
theorem main_theorem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (S ≠ ⊤ → ∀ f : AddAut (ReducedFinAddPowerMonoid S),
      f = AddEquiv.refl (ReducedFinAddPowerMonoid S)) ∧
    (S = ⊤ → ∀ f : AddAut (ReducedFinAddPowerMonoid ℕ),
      f = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) ∨ f = reversionAddAut) ∧
    reversionAddAut ≠ AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) ∧
    reversionAddAut.trans reversionAddAut = AddEquiv.refl (ReducedFinAddPowerMonoid ℕ) :=
  ⟨fun hne f ↦ addAut_eq_refl_of_ne_top hS hne f,
   fun _ f ↦ addAut_nat_eq_refl_or_reversion f,
   reversionAddAut_ne_refl,
   reversionAddAut_trans_self⟩

end MainTheorem

section IntendedDomainWitness

/-- The additive submonoid $\langle 2, 3 \rangle = \{0, 2, 3, 4, \dots\} \le \mathbb{N}$ is a
numerical monoid. -/
theorem closure_two_three_isNumericalSemigroup :
    (AddSubmonoid.closure ({2, 3} : Set ℕ)).IsNumericalSemigroup :=
  (AddSubmonoid.isNumericalSemigroup_closure_pair_iff 2 3).mpr (by decide)

/-- The numerical monoid $\langle 2, 3 \rangle$ is proper ($\langle 2, 3 \rangle \neq \mathbb{N}$)
since $1 \notin \langle 2, 3 \rangle$. -/
theorem closure_two_three_ne_top :
    AddSubmonoid.closure ({2, 3} : Set ℕ) ≠ ⊤ := by
  intro htop
  have h1 : (1 : ℕ) ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) := by rw [htop]; trivial
  have hbound : ∀ x ∈ AddSubmonoid.closure ({2, 3} : Set ℕ), x = 0 ∨ 2 ≤ x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      omega
    | zero => exact Or.inl rfl
    | add y z _ _ ihy ihz => omega
  have := hbound 1 h1
  omega

/-- Concrete specialization of Theorem 1.1:
$\mathrm{Aut}(\mathcal{P}_{\mathrm{fin}, 0}(\langle 2, 3 \rangle))$ is trivial. -/
theorem addAut_closure_two_three_eq_refl
    (f : AddAut (ReducedFinAddPowerMonoid (AddSubmonoid.closure ({2, 3} : Set ℕ)))) :
    f = AddEquiv.refl (ReducedFinAddPowerMonoid (AddSubmonoid.closure ({2, 3} : Set ℕ))) :=
  addAut_eq_refl_of_ne_top closure_two_three_isNumericalSemigroup closure_two_three_ne_top f

end IntendedDomainWitness

end Papers.arxiv_2607_23301
