module
/- Source paper attribution (adapted work):
   Authors: Li-Hong Xie.
   Title: "Answer some Tkachenko's questions in factorizable semitopological groups",
   arXiv:2610.15385 (v1), https://arxiv.org/abs/2610.15385.
   Copyright (c) 2026 Li-Hong Xie. Source paper licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
   No endorsement by the original author or licensor is implied. -/

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Separation.Semiregular
public import Papers.arxiv_2610_15385.ConeExample
public import Papers.arxiv_2610_15385.PositiveFactorization
public import Papers.arxiv_2610_15385.Reflections
public import Papers.arxiv_2610_15385.UniversalExtension

/-!
# Amplification of Non-First-Countable Reflections to Factorization Obstructions

This module formalizes Section 3 (Theorems 3.4–3.5 and Remarks 3.6–3.7) and Corollary 4.7 of
`arXiv:2610.15385v1`:

- **Theorem 3.4**: Given any countable first-countable
  semitopological group $G_0$ whose continuous real-valued functions separate points and whose
  Tychonoff reflection $Y_0 = \mathrm{Tych}(G_0)$ is not first-countable, the product
  $H = G_0 \times B$ with the Polish abelian topological group
  $B = \mathbb{R}^{G_0} \times \mathbb{Z}^{G_0 \times \mathbb{N}^+}$ is second-countable, its
  regular and Tychonoff reflections coincide with a Tychonoff semitopological group $Z$ having a
  countable network (with bijective canonical map $r : H \to Z$), the universal $[0, 1]$-valued
  slice function $F \in C(H, [0, 1])$ does not factor through any continuous homomorphism from $H$
  to a regular $T_1$ (`T3Space`) first-countable semitopological group, and the induced function
  $\bar{F} \in C(Z, [0, 1])$ ($F = \bar{F} \circ r$) does not factor through any continuous
  homomorphism from $Z$ to any first-countable semitopological group.
- **Theorem 3.5**: Instantiating Theorem 3.4 with the cone
  group $G_0 = (\mathbb{Q}^2, \tau)$ produces a Hausdorff, second-countable, semiregular
  quasitopological abelian group $H$ that is $(\mathbb{R}, \mathbb{SCSG})$-factorizable (and
  $(\mathbb{R}, \mathbb{SCQG})$-factorizable) yet not $(\mathbb{R}, \mathbb{FCSG}_r)$-factorizable,
  while neither $\mathrm{Reg}(H)$ nor $\mathrm{Tych}(H)$ is
  $(\mathbb{R}, \mathbb{FCSG})$-factorizable.
- **Remark 3.6**: Negative answers to Tkachenko's Questions 1, 2, 3, and 4
  (Problems 6.1, 6.2, 6.4, and 6.5 of Tkachenko 2026) witnessed by $H$.
- **Remark 3.7**: Counterexample witness $H$ to the
  semitopological and quasitopological factorization claims in Peng–Wang (2025, Theorem 4.2 and
  Proposition 4.20).
- **Corollary 4.7** (line 1047): The cone group $G$ and its reflections $\mathrm{Reg}(G)$ and
  $\mathrm{Tych}(G)$ are all $(\mathbb{R}, \mathbb{SCQG}_t)$-factorizable.

## Main declarations

- `Papers.arxiv_2610_15385.SemitopologicalAddGroup.amplification`:
  Theorem 3.4 for additive semitopological groups.
- `Papers.arxiv_2610_15385.SemitopologicalGroup.amplification`:
  Theorem 3.4 for multiplicative semitopological groups.
- `Papers.arxiv_2610_15385.exists_semiregular_quasitopological_factorization_obstruction`,
  `Papers.arxiv_2610_15385.exists_semiregular_quasitopological_factorization_obstruction_mul`:
  Theorem 3.5 in additive and multiplicative form.
- `Papers.arxiv_2610_15385.answers_tkachenko_questions_1_to_4`:
  Remark 3.6 resolving Tkachenko's Questions 1–4 negatively.
- `Papers.arxiv_2610_15385.peng_wang_counterexample`:
  Remark 3.7 counterexample witness.
- `Papers.arxiv_2610_15385.ConeGroup.isSpaceFactorizable_real_isSCQGTych_self_and_reflections`:
  Corollary 4.7 on $(\mathbb{R}, \mathbb{SCQG}_t)$-factorizability of $G$, $\mathrm{Reg}(G)$, and
  $\mathrm{Tych}(G)$.

## Source correspondence

In `arXiv:2610.15385v1` (`factorizable-semitopological-groups.tex`):
- Theorem 3.4:
  `SemitopologicalAddGroup.amplification`, `SemitopologicalGroup.amplification`.
- Theorem 3.5:
  `exists_semiregular_quasitopological_factorization_obstruction`,
  `exists_semiregular_quasitopological_factorization_obstruction_mul`.
- Remark 3.6:
  `answers_tkachenko_questions_1_to_4`.
- Remark 3.7:
  `peng_wang_counterexample`.
- Corollary 4.7 (lines 1047–1050):
  `ConeGroup.isSpaceFactorizable_real_isSCQGTych_self_and_reflections`.

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2610_15385

open Cardinal Filter Set Topology _root_.TopologicalSpace

section NetworkWeightAux

private lemma exists_countable_isTopologicalNetwork_of_continuous_surjective
    {H : Type u} {Z : Type v} [TopologicalSpace H] [TopologicalSpace Z]
    [SecondCountableTopology H] {r : H → Z}
    (hr_cont : Continuous r) (hr_surj : Function.Surjective r) :
    ∃ 𝒩 : Set (Set Z), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩 := by
  let ℬ : Set (Set H) := countableBasis H
  have hℬ_basis : IsTopologicalBasis ℬ := isBasis_countableBasis H
  have hℬ_count : ℬ.Countable := countable_countableBasis H
  refine ⟨(fun B : Set H ↦ r '' B) '' ℬ, hℬ_count.image _, ?_⟩
  rw [isTopologicalNetwork_iff]
  intro U hU z hzU
  rcases hr_surj z with ⟨x, rfl⟩
  rcases hℬ_basis.exists_subset_of_mem_open hzU (hU.preimage hr_cont) with ⟨B, hBℬ, hxB, hBU⟩
  exact ⟨r '' B, ⟨B, hBℬ, rfl⟩, mem_image_of_mem r hxB, image_subset_iff.mpr hBU⟩

private lemma networkWeight_le_aleph0_of_continuous_surjective
    {H : Type u} {Z : Type v} [TopologicalSpace H] [TopologicalSpace Z]
    [SecondCountableTopology H] {r : H → Z}
    (hr_cont : Continuous r) (hr_surj : Function.Surjective r) :
    networkWeight Z ≤ Cardinal.aleph0 := by
  rcases exists_countable_isTopologicalNetwork_of_continuous_surjective hr_cont hr_surj with
    ⟨𝒩, h𝒩_count, h𝒩⟩
  exact (networkWeight_le_of_isTopologicalNetwork h𝒩).trans
    (Cardinal.mk_le_aleph0_iff.mpr h𝒩_count)

end NetworkWeightAux

section AmplificationTheorem

namespace SemitopologicalAddGroup

private lemma exists_reflections_of_separatesPoints
    {H : Type u} [AddGroup H] [TopologicalSpace H] [SecondCountableTopology H]
    (hsep : SeparatesPoints {f : H → ℝ | Continuous f}) :
    IsAddRegularReflection H (WeakReal H) (WeakReal.weakRealAddHom H) ∧
      IsAddTychonoffReflection H (WeakReal H) (WeakReal.weakRealAddHom H) ∧
      Function.Bijective (WeakReal.weakRealAddHom H) ∧
      (∃ 𝒩 : Set (Set (WeakReal H)), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) ∧
      networkWeight (WeakReal H) ≤ Cardinal.aleph0 := by
  have hreg := WeakReal.isAddRegularReflection_of_lindelofSpace (H := H) hsep
  have htych := WeakReal.isAddTychonoffReflection (H := H) hsep
  have hbij : Function.Bijective (WeakReal.weakRealAddHom H) :=
    ⟨fun _ _ h ↦ congrArg WeakReal.toWeak h, WeakReal.ofWeak_surjective⟩
  have hnet := exists_countable_isTopologicalNetwork_of_continuous_surjective
    (WeakReal.continuous_ofWeak (H := H)) (WeakReal.ofWeak_surjective (H := H))
  have hnw := networkWeight_le_aleph0_of_continuous_surjective
    (WeakReal.continuous_ofWeak (H := H)) (WeakReal.ofWeak_surjective (H := H))
  exact ⟨hreg, htych, hbij, hnet, hnw⟩

private lemma not_exists_hom_factor_prod_Icc_of_regular
    {G₀ : Type u} [AddGroup G₀] [TopologicalSpace G₀]
    [Countable G₀] [FirstCountableTopology G₀]
    (hsep : SeparatesPoints {f : G₀ → ℝ | Continuous f})
    {Y₀ : Type u} [AddGroup Y₀] [TopologicalSpace Y₀] {q₀ : G₀ →+ Y₀}
    (hq₀ : IsAddTychonoffReflection G₀ Y₀ q₀)
    (hY₀_not_fc : ¬ FirstCountableTopology Y₀) :
    let B := TopologicalSpace.UniversalParamGroup G₀
    let F := TopologicalSpace.universalContinuousMapIcc G₀
    ∀ (L : Type v) [AddGroup L] [TopologicalSpace L] [T3Space L]
      [FirstCountableTopology L] [SeparatelyContinuousAdd L]
      (p : G₀ × B →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
      Continuous p → (∀ z : G₀ × B, F z = h (p z)) → False := by
  intro B F L _ _ _ _ _ p h hpc hfac
  have _ : T35Space Y₀ := hq₀.1
  have hreg_G₀ := WeakReal.isAddRegularReflection_of_lindelofSpace (H := G₀) hsep
  have htych_G₀ := WeakReal.isAddTychonoffReflection (H := G₀) hsep
  have _ : T35Space (WeakReal G₀) := htych_G₀.1
  let eY₀ : Y₀ ≃ₜ+ WeakReal G₀ := hq₀.continuousAddEquiv htych_G₀
  let p₀ : G₀ → L := fun x ↦ p (x, 0)
  have hp₀_cont : Continuous p₀ := hpc.comp (continuous_id.prodMk continuous_const)
  rcases hreg_G₀.existsUnique_of_t3Space p₀ hp₀_cont with ⟨a₀, ⟨ha₀_cont, ha₀_eq⟩, _⟩
  let a : Y₀ → L := a₀ ∘ eY₀
  have ha_cont : Continuous a := ha₀_cont.comp eY₀.continuous_toFun
  have ha_eq : ∀ x : G₀, p₀ x = a (q₀ x) := fun x ↦ by
    have hq_compat : WeakReal.weakRealAddHom G₀ x = eY₀ (q₀ x) :=
      congrFun (Classical.choose_spec
        (hq₀.2.2.2 (WeakReal G₀) (WeakReal.weakRealAddHom G₀)
          WeakReal.continuous_ofWeak)).1.2 x
    calc p₀ x = a₀ (WeakReal.weakRealAddHom G₀ x) := congrFun ha₀_eq x
      _ = a (q₀ x) := congrArg a₀ hq_compat
  have hfactor : ∀ φ : C(Y₀, Set.Icc (0 : ℝ) 1),
      ∃ u : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y₀, φ y = u (a y) := by
    intro φ
    let φq : C(G₀, Set.Icc (0 : ℝ) 1) := ⟨φ ∘ q₀, φ.continuous.comp hq₀.2.1⟩
    rcases TopologicalSpace.exists_universalContinuousMapIcc_eq φq with ⟨bφ, hbφ⟩
    let cφ : L := p (0, bφ)
    let u_fun : L → Set.Icc (0 : ℝ) 1 := fun t ↦ h (t + cφ)
    have hu_cont : Continuous u_fun := h.continuous.comp (continuous_add_const cφ)
    refine ⟨⟨u_fun, hu_cont⟩, fun y ↦ ?_⟩
    rcases hq₀.2.2.1 y with ⟨x, rfl⟩
    have h1 : φ (q₀ x) = F (x, bφ) := (hbφ x).symm
    have h2 : F (x, bφ) = h (p (x, bφ)) := hfac (x, bφ)
    have hx_split : ((x, bφ) : G₀ × B) = (x, 0) + (0, bφ) := by ext <;> simp
    have hp_split : p (x, bφ) = a (q₀ x) + cφ := by
      rw [hx_split, map_add]
      exact congrArg (· + cφ) (ha_eq x)
    exact h1.trans (h2.trans (congrArg h hp_split))
  have ha_emb : IsEmbedding a :=
    TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp ha_cont hfactor
  exact hY₀_not_fc ha_emb.isInducing.firstCountableTopology

private lemma not_exists_hom_factor_weakReal_Icc
    {G₀ : Type u} [AddGroup G₀] [TopologicalSpace G₀]
    [Countable G₀] [FirstCountableTopology G₀]
    (hsep : SeparatesPoints {f : G₀ → ℝ | Continuous f})
    {Y₀ : Type u} [AddGroup Y₀] [TopologicalSpace Y₀] {q₀ : G₀ →+ Y₀}
    (hq₀ : IsAddTychonoffReflection G₀ Y₀ q₀)
    (hY₀_not_fc : ¬ FirstCountableTopology Y₀) :
    let B := TopologicalSpace.UniversalParamGroup G₀
    let H := G₀ × B
    let Z := WeakReal H
    let F := TopologicalSpace.universalContinuousMapIcc G₀
    let Fbar : C(Z, Set.Icc (0 : ℝ) 1) :=
      ⟨fun z ↦ F z.toWeak, continuous_induced_rng.mpr
        (WeakReal.continuous_comp_toWeak (continuous_subtype_val.comp F.continuous))⟩
    ∀ (L : Type v) [AddGroup L] [TopologicalSpace L]
      [FirstCountableTopology L] [SeparatelyContinuousAdd L]
      (p : Z →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
      Continuous p → (∀ z : Z, Fbar z = h (p z)) → False := by
  intro B H Z F Fbar L _ _ _ _ p h hpc hfac
  have _ : T35Space Y₀ := hq₀.1
  let r : H →+ Z := WeakReal.weakRealAddHom H
  let r₀ : G₀ → Z := fun x ↦ r (x, 0)
  have hr₀_cont : Continuous r₀ :=
    WeakReal.continuous_ofWeak.comp (continuous_id.prodMk continuous_const)
  have _ : T35Space Z := WeakReal.t35Space (by
    intro z₁ z₂ hne
    by_cases hx : z₁.1 = z₂.1
    · have hb : z₁.2 ≠ z₂.2 := fun hb ↦ hne (Prod.ext hx hb)
      rcases TopologicalSpace.UniversalParamGroup.separatesPoints_continuous_real G₀ hb with
        ⟨g, hgc, hgne⟩
      exact ⟨g ∘ Prod.snd, hgc.comp continuous_snd, hgne⟩
    · rcases hsep hx with ⟨f, hfc, hfne⟩
      exact ⟨f ∘ Prod.fst, hfc.comp continuous_fst, hfne⟩)
  rcases hq₀.existsUnique_of_t35Space r₀ hr₀_cont with ⟨s, ⟨hs_cont, hs_eq⟩, _⟩
  let a : Y₀ → L := p ∘ s
  have ha_cont : Continuous a := hpc.comp hs_cont
  have hfactor : ∀ φ : C(Y₀, Set.Icc (0 : ℝ) 1),
      ∃ u : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y₀, φ y = u (a y) := by
    intro φ
    let φq : C(G₀, Set.Icc (0 : ℝ) 1) := ⟨φ ∘ q₀, φ.continuous.comp hq₀.2.1⟩
    rcases TopologicalSpace.exists_universalContinuousMapIcc_eq φq with ⟨bφ, hbφ⟩
    let cφ : L := p (r (0, bφ))
    let u_fun : L → Set.Icc (0 : ℝ) 1 := fun t ↦ h (t + cφ)
    have hu_cont : Continuous u_fun := h.continuous.comp (continuous_add_const cφ)
    refine ⟨⟨u_fun, hu_cont⟩, fun y ↦ ?_⟩
    rcases hq₀.2.2.1 y with ⟨x, rfl⟩
    have h1 : φ (q₀ x) = F (x, bφ) := (hbφ x).symm
    have h2 : F (x, bφ) = h (p (r (x, bφ))) := hfac (r (x, bφ))
    have hx_split : ((x, bφ) : G₀ × B) = (x, 0) + (0, bφ) := by ext <;> simp
    have hp_split : p (r (x, bφ)) = a (q₀ x) + cφ := by
      rw [hx_split, map_add, map_add]
      have hs_x : r₀ x = s (q₀ x) := congrFun hs_eq x
      have ha_x : p (r (x, 0)) = a (q₀ x) := congrArg p hs_x
      exact congrArg (· + cφ) ha_x
    exact h1.trans (h2.trans (congrArg h hp_split))
  have ha_emb : IsEmbedding a :=
    TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp ha_cont hfactor
  exact hY₀_not_fc ha_emb.isInducing.firstCountableTopology

/-- **Theorem 3.4 (, additive form)**:
Let $G_0$ be a countable first-countable semitopological group whose continuous real-valued
functions separate points, and suppose that its Tychonoff reflection $Y_0 = \mathrm{Tych}(G_0)$ is
not first-countable. With the Polish abelian topological group
$B = \mathrm{UniversalParamGroup}\ G_0 =
  \mathbb{R}^{G_0} \times \mathbb{Z}^{G_0 \times \mathbb{N}^+}$
and universal slice function $F \in C(G_0 \times B, [0, 1])$, the product $H = G_0 \times B$
satisfies:
- **(i)** $H$ is second-countable, and its regular and Tychonoff reflections coincide with the
  Tychonoff semitopological group $Z = \mathrm{WeakReal}(H)$ having a countable network, with
  bijective canonical map $r : H \to+ Z$;
- **(ii)** $F$ does not factor through any continuous homomorphism from $H$ to a regular $T_1$
  first-countable semitopological group;
- **(iii)** Writing $F = \bar{F} \circ r$, $\bar{F} \in C(Z, [0, 1])$ does not factor through any
  continuous homomorphism from $Z$ to any first-countable semitopological group;
- **(iv)** If $G_0$ is quasitopological, abelian, or semiregular, then $H$ (and $Z$ for
  quasitopological/abelian) inherits the corresponding property. -/
theorem amplification
    (G₀ : Type u) [AddGroup G₀] [TopologicalSpace G₀]
    [Countable G₀] [FirstCountableTopology G₀] [SeparatelyContinuousAdd G₀]
    (hsep : SeparatesPoints {f : G₀ → ℝ | Continuous f})
    {Y₀ : Type u} [AddGroup Y₀] [TopologicalSpace Y₀] {q₀ : G₀ →+ Y₀}
    (hq₀ : IsAddTychonoffReflection G₀ Y₀ q₀)
    (hY₀_not_fc : ¬ FirstCountableTopology Y₀) :
    let B := TopologicalSpace.UniversalParamGroup G₀
    let H := G₀ × B
    let Z := WeakReal H
    let r : H →+ Z := WeakReal.weakRealAddHom H
    let F : C(H, Set.Icc (0 : ℝ) 1) := TopologicalSpace.universalContinuousMapIcc G₀
    let Fbar : C(Z, Set.Icc (0 : ℝ) 1) :=
      ⟨fun z ↦ F z.toWeak, continuous_induced_rng.mpr
        (WeakReal.continuous_comp_toWeak (continuous_subtype_val.comp F.continuous))⟩
    PolishSpace B ∧ IsTopologicalAddGroup B ∧
      SecondCountableTopology H ∧ SeparatelyContinuousAdd H ∧
      IsAddRegularReflection H Z r ∧ IsAddTychonoffReflection H Z r ∧
      Function.Bijective r ∧ T35Space Z ∧ SeparatelyContinuousAdd Z ∧
      (∃ 𝒩 : Set (Set Z), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) ∧
      networkWeight Z ≤ Cardinal.aleph0 ∧
      (∀ (L : Type v) [AddGroup L] [TopologicalSpace L] [T3Space L]
        [FirstCountableTopology L] [SeparatelyContinuousAdd L]
        (p : H →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : H, F z = h (p z)) → False) ∧
      (∀ z : H, F z = Fbar (r z)) ∧
      (∀ (L : Type v) [AddGroup L] [TopologicalSpace L]
        [FirstCountableTopology L] [SeparatelyContinuousAdd L]
        (p : Z →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : Z, Fbar z = h (p z)) → False) ∧
      (ContinuousNeg G₀ → ContinuousNeg H ∧ ContinuousNeg Z) ∧
      (IsSemiregularSpace G₀ → IsSemiregularSpace H) := by
  intro B H Z r F Fbar
  have hsep_B : SeparatesPoints {g : B → ℝ | Continuous g} :=
    TopologicalSpace.UniversalParamGroup.separatesPoints_continuous_real G₀
  have hsep_H : SeparatesPoints {f : H → ℝ | Continuous f} := by
    intro z₁ z₂ hne
    by_cases hx : z₁.1 = z₂.1
    · have hb : z₁.2 ≠ z₂.2 := fun hb ↦ hne (Prod.ext hx hb)
      rcases hsep_B hb with ⟨g, hgc, hgne⟩
      exact ⟨g ∘ Prod.snd, hgc.comp continuous_snd, hgne⟩
    · rcases hsep hx with ⟨f, hfc, hfne⟩
      exact ⟨f ∘ Prod.fst, hfc.comp continuous_fst, hfne⟩
  have hrefl := exists_reflections_of_separatesPoints hsep_H
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    hrefl.1, hrefl.2.1, hrefl.2.2.1, hrefl.2.1.1, inferInstance,
    hrefl.2.2.2.1, hrefl.2.2.2.2,
    not_exists_hom_factor_prod_Icc_of_regular hsep hq₀ hY₀_not_fc,
    fun _ ↦ rfl,
    not_exists_hom_factor_weakReal_Icc hsep hq₀ hY₀_not_fc,
    fun hneg ↦ ⟨inferInstance, inferInstance⟩,
    fun hsr ↦ inferInstance⟩

end SemitopologicalAddGroup

namespace SemitopologicalGroup

/-- **Theorem 3.4 (, multiplicative form)**:
Multiplicative counterpart of `SemitopologicalAddGroup.amplification` via
`B = Multiplicative (TopologicalSpace.UniversalParamGroup G₀)`. -/
theorem amplification
    (G₀ : Type u) [Group G₀] [TopologicalSpace G₀]
    [Countable G₀] [FirstCountableTopology G₀] [SeparatelyContinuousMul G₀]
    (hsep : SeparatesPoints {f : G₀ → ℝ | Continuous f})
    {Y₀ : Type u} [Group Y₀] [TopologicalSpace Y₀] {q₀ : G₀ →* Y₀}
    (hq₀ : IsTychonoffReflection G₀ Y₀ q₀)
    (hY₀_not_fc : ¬ FirstCountableTopology Y₀) :
    let B := Multiplicative (TopologicalSpace.UniversalParamGroup G₀)
    let H := G₀ × B
    let Z := WeakReal H
    let r : H →* Z := WeakReal.weakRealHom H
    let toAdd : H → G₀ × TopologicalSpace.UniversalParamGroup G₀ :=
      fun z ↦ (z.1, Multiplicative.toAdd z.2)
    let F : C(H, Set.Icc (0 : ℝ) 1) :=
      (TopologicalSpace.universalContinuousMapIcc G₀).comp ⟨toAdd, continuous_fst.prodMk
        (continuous_toAdd.comp continuous_snd)⟩
    let Fbar : C(Z, Set.Icc (0 : ℝ) 1) :=
      ⟨fun z ↦ F z.toWeak, continuous_induced_rng.mpr
        (WeakReal.continuous_comp_toWeak (continuous_subtype_val.comp F.continuous))⟩
    PolishSpace B ∧ IsTopologicalGroup B ∧
      SecondCountableTopology H ∧ SeparatelyContinuousMul H ∧
      IsRegularReflection H Z r ∧ IsTychonoffReflection H Z r ∧
      Function.Bijective r ∧ T35Space Z ∧ SeparatelyContinuousMul Z ∧
      (∃ 𝒩 : Set (Set Z), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) ∧
      networkWeight Z ≤ Cardinal.aleph0 ∧
      (∀ (L : Type v) [Group L] [TopologicalSpace L] [T3Space L]
        [FirstCountableTopology L] [SeparatelyContinuousMul L]
        (p : H →* L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : H, F z = h (p z)) → False) ∧
      (∀ z : H, F z = Fbar (r z)) ∧
      (∀ (L : Type v) [Group L] [TopologicalSpace L]
        [FirstCountableTopology L] [SeparatelyContinuousMul L]
        (p : Z →* L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : Z, Fbar z = h (p z)) → False) ∧
      (ContinuousInv G₀ → ContinuousInv H ∧ ContinuousInv Z) ∧
      (IsSemiregularSpace G₀ → IsSemiregularSpace H) := by
  intro B H Z r toAdd F Fbar
  have _ : T35Space Y₀ := hq₀.1
  have hsep_B : SeparatesPoints {g : B → ℝ | Continuous g} :=
    separatesPoints_continuous_of_t35Space
  have hsep_H : SeparatesPoints {f : H → ℝ | Continuous f} := by
    intro z₁ z₂ hne
    by_cases hx : z₁.1 = z₂.1
    · have hb : z₁.2 ≠ z₂.2 := fun hb ↦ hne (Prod.ext hx hb)
      rcases hsep_B hb with ⟨g, hgc, hgne⟩
      exact ⟨g ∘ Prod.snd, hgc.comp continuous_snd, hgne⟩
    · rcases hsep hx with ⟨f, hfc, hfne⟩
      exact ⟨f ∘ Prod.fst, hfc.comp continuous_fst, hfne⟩
  have hreg := WeakReal.isRegularReflection_of_lindelofSpace (H := H) hsep_H
  have htych := WeakReal.isTychonoffReflection (H := H) hsep_H
  have hbij : Function.Bijective r :=
    ⟨fun _ _ h ↦ congrArg WeakReal.toWeak h, WeakReal.ofWeak_surjective⟩
  have hnet := exists_countable_isTopologicalNetwork_of_continuous_surjective
    (WeakReal.continuous_ofWeak (H := H)) (WeakReal.ofWeak_surjective (H := H))
  have hnw := networkWeight_le_aleph0_of_continuous_surjective
    (WeakReal.continuous_ofWeak (H := H)) (WeakReal.ofWeak_surjective (H := H))
  have hnot_H : ∀ (L : Type v) [Group L] [TopologicalSpace L] [T3Space L]
      [FirstCountableTopology L] [SeparatelyContinuousMul L]
      (p : H →* L) (h : C(L, Set.Icc (0 : ℝ) 1)),
      Continuous p → (∀ z : H, F z = h (p z)) → False := by
    intro L _ _ _ _ _ p h hpc hfac
    have hreg_G₀ := WeakReal.isRegularReflection_of_lindelofSpace (H := G₀) hsep
    have htych_G₀ := WeakReal.isTychonoffReflection (H := G₀) hsep
    have _ : T35Space (WeakReal G₀) := htych_G₀.1
    let eY₀ : Y₀ ≃ₜ* WeakReal G₀ := hq₀.continuousMulEquiv htych_G₀
    let p₀ : G₀ → L := fun x ↦ p (x, 1)
    have hp₀_cont : Continuous p₀ := hpc.comp (continuous_id.prodMk continuous_const)
    rcases hreg_G₀.existsUnique_of_t3Space p₀ hp₀_cont with ⟨a₀, ⟨ha₀_cont, ha₀_eq⟩, _⟩
    let a : Y₀ → L := a₀ ∘ eY₀
    have ha_cont : Continuous a := ha₀_cont.comp eY₀.continuous_toFun
    have ha_eq : ∀ x : G₀, p₀ x = a (q₀ x) := fun x ↦ by
      have hq_compat : WeakReal.weakRealHom G₀ x = eY₀ (q₀ x) :=
        congrFun (Classical.choose_spec
          (hq₀.2.2.2 (WeakReal G₀) (WeakReal.weakRealHom G₀)
            WeakReal.continuous_ofWeak)).1.2 x
      calc p₀ x = a₀ (WeakReal.weakRealHom G₀ x) := congrFun ha₀_eq x
        _ = a (q₀ x) := congrArg a₀ hq_compat
    have hfactor : ∀ φ : C(Y₀, Set.Icc (0 : ℝ) 1),
        ∃ u : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y₀, φ y = u (a y) := by
      intro φ
      let φq : C(G₀, Set.Icc (0 : ℝ) 1) := ⟨φ ∘ q₀, φ.continuous.comp hq₀.2.1⟩
      rcases TopologicalSpace.exists_universalContinuousMapIcc_eq φq with ⟨bφ_add, hbφ⟩
      let bφ : B := Multiplicative.ofAdd bφ_add
      let cφ : L := p (1, bφ)
      let u_fun : L → Set.Icc (0 : ℝ) 1 := fun t ↦ h (t * cφ)
      have hu_cont : Continuous u_fun := h.continuous.comp (continuous_mul_const cφ)
      refine ⟨⟨u_fun, hu_cont⟩, fun y ↦ ?_⟩
      rcases hq₀.2.2.1 y with ⟨x, rfl⟩
      have h1 : φ (q₀ x) = F (x, bφ) := (hbφ x).symm
      have h2 : F (x, bφ) = h (p (x, bφ)) := hfac (x, bφ)
      have hx_split : ((x, bφ) : G₀ × B) = (x, 1) * (1, bφ) := by ext <;> simp
      have hp_split : p (x, bφ) = a (q₀ x) * cφ := by
        rw [hx_split, map_mul]
        exact congrArg (· * cφ) (ha_eq x)
      exact h1.trans (h2.trans (congrArg h hp_split))
    have ha_emb : IsEmbedding a :=
      TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp ha_cont hfactor
    exact hY₀_not_fc ha_emb.isInducing.firstCountableTopology
  have hnot_Z : ∀ (L : Type v) [Group L] [TopologicalSpace L]
      [FirstCountableTopology L] [SeparatelyContinuousMul L]
      (p : Z →* L) (h : C(L, Set.Icc (0 : ℝ) 1)),
      Continuous p → (∀ z : Z, Fbar z = h (p z)) → False := by
    intro L _ _ _ _ p h hpc hfac
    let r₀ : G₀ → Z := fun x ↦ r (x, 1)
    have hr₀_cont : Continuous r₀ :=
      WeakReal.continuous_ofWeak.comp (continuous_id.prodMk continuous_const)
    have _ : T35Space Z := htych.1
    rcases hq₀.existsUnique_of_t35Space r₀ hr₀_cont with ⟨s, ⟨hs_cont, hs_eq⟩, _⟩
    let a : Y₀ → L := p ∘ s
    have ha_cont : Continuous a := hpc.comp hs_cont
    have hfactor : ∀ φ : C(Y₀, Set.Icc (0 : ℝ) 1),
        ∃ u : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y₀, φ y = u (a y) := by
      intro φ
      let φq : C(G₀, Set.Icc (0 : ℝ) 1) := ⟨φ ∘ q₀, φ.continuous.comp hq₀.2.1⟩
      rcases TopologicalSpace.exists_universalContinuousMapIcc_eq φq with ⟨bφ_add, hbφ⟩
      let bφ : B := Multiplicative.ofAdd bφ_add
      let cφ : L := p (r (1, bφ))
      let u_fun : L → Set.Icc (0 : ℝ) 1 := fun t ↦ h (t * cφ)
      have hu_cont : Continuous u_fun := h.continuous.comp (continuous_mul_const cφ)
      refine ⟨⟨u_fun, hu_cont⟩, fun y ↦ ?_⟩
      rcases hq₀.2.2.1 y with ⟨x, rfl⟩
      have h1 : φ (q₀ x) = F (x, bφ) := (hbφ x).symm
      have h2 : F (x, bφ) = h (p (r (x, bφ))) := hfac (r (x, bφ))
      have hx_split : ((x, bφ) : G₀ × B) = (x, 1) * (1, bφ) := by ext <;> simp
      have hp_split : p (r (x, bφ)) = a (q₀ x) * cφ := by
        rw [hx_split, map_mul, map_mul]
        have hs_x : r₀ x = s (q₀ x) := congrFun hs_eq x
        have ha_x : p (r (x, 1)) = a (q₀ x) := congrArg p hs_x
        exact congrArg (· * cφ) ha_x
      exact h1.trans (h2.trans (congrArg h hp_split))
    have ha_emb : IsEmbedding a :=
      TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp ha_cont hfactor
    exact hY₀_not_fc ha_emb.isInducing.firstCountableTopology
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance,
    hreg, htych, hbij, htych.1, inferInstance, hnet, hnw, hnot_H, fun _ ↦ rfl, hnot_Z,
    fun hinv ↦ ⟨inferInstance, inferInstance⟩,
    fun hsr ↦ inferInstance⟩

end SemitopologicalGroup

end AmplificationTheorem

section MainFactorizationObstruction

/-- The concrete second-countable Hausdorff semiregular quasitopological abelian group
$H = \mathrm{ConeGroup} \times \mathrm{UniversalParamGroup}\ \mathrm{ConeGroup}$ of Theorem 3.5. -/
abbrev AmplificationGroup : Type := ConeGroup × TopologicalSpace.UniversalParamGroup ConeGroup

/-- **Theorem 3.5 (, additive form)**:
There exist a Hausdorff, second-countable, semiregular quasitopological abelian group $H$
(`AmplificationGroup`) and $F \in C(H, [0, 1])$ such that:
- **(i)** the regular and Tychonoff reflections of $H$ coincide with a Tychonoff quasitopological
  abelian group $Z = \mathrm{WeakReal}(H)$ having a countable network, with bijective canonical map
  $r : H \to+ Z$;
- **(ii)** $F$ does not factor through any continuous homomorphism from $H$ to a regular
  first-countable semitopological group;
- **(iii)** writing $F = \bar{F} \circ r$, $\bar{F} \in C(Z, [0, 1])$ does not factor through any
  continuous homomorphism from $Z$ to any first-countable semitopological group;
- **(iv)** $H$ is $(\mathbb{R}, \mathbb{SCSG})$-factorizable (and
  $(\mathbb{R}, \mathbb{SCQG})$-factorizable) yet not $(\mathbb{R}, \mathbb{FCSG}_r)$-factorizable,
  while neither $\mathrm{Reg}(H)$ nor $\mathrm{Tych}(H)$ is
  $(\mathbb{R}, \mathbb{FCSG})$-factorizable. -/
theorem exists_semiregular_quasitopological_factorization_obstruction :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : TopologicalSpace H)
      (_ : SeparatelyContinuousAdd H) (_ : ContinuousNeg H)
      (_ : T2Space H) (_ : SecondCountableTopology H) (_ : IsSemiregularSpace H)
      (Z : Type) (_ : AddCommGroup Z) (_ : TopologicalSpace Z)
      (_ : SeparatelyContinuousAdd Z) (_ : ContinuousNeg Z) (_ : T35Space Z)
      (r : H →+ Z) (F : C(H, Set.Icc (0 : ℝ) 1)) (Fbar : C(Z, Set.Icc (0 : ℝ) 1)),
      IsAddRegularReflection H Z r ∧ IsAddTychonoffReflection H Z r ∧
      Function.Bijective r ∧
      (∃ 𝒩 : Set (Set Z), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) ∧
      networkWeight Z ≤ Cardinal.aleph0 ∧
      (∀ (L : Type) [AddGroup L] [TopologicalSpace L] [T3Space L]
        [FirstCountableTopology L] [SeparatelyContinuousAdd L]
        (p : H →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : H, F z = h (p z)) → False) ∧
      (∀ z : H, F z = Fbar (r z)) ∧
      (∀ (L : Type) [AddGroup L] [TopologicalSpace L]
        [FirstCountableTopology L] [SeparatelyContinuousAdd L]
        (p : Z →+ L) (h : C(L, Set.Icc (0 : ℝ) 1)),
        Continuous p → (∀ z : Z, Fbar z = h (p z)) → False) ∧
      SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSG H ℝ ∧
      SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCQG H ℝ ∧
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGReg H ℝ ∧
      (∀ (Z_reg : Type) [AddGroup Z_reg] [TopologicalSpace Z_reg] {r_reg : H →+ Z_reg},
        IsAddRegularReflection H Z_reg r_reg →
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG Z_reg ℝ) ∧
      (∀ (Z_tych : Type) [AddGroup Z_tych] [TopologicalSpace Z_tych] {r_tych : H →+ Z_tych},
        IsAddTychonoffReflection H Z_tych r_tych →
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable
            SemitopologicalAddGroup.IsFCSG Z_tych ℝ) := by
  let H : Type := AmplificationGroup
  let Z : Type := WeakReal H
  let r : H →+ Z := WeakReal.weakRealAddHom H
  let F : C(H, Set.Icc (0 : ℝ) 1) := TopologicalSpace.universalContinuousMapIcc ConeGroup
  let Fbar : C(Z, Set.Icc (0 : ℝ) 1) :=
    ⟨fun z ↦ F z.toWeak, continuous_induced_rng.mpr
      (WeakReal.continuous_comp_toWeak (continuous_subtype_val.comp F.continuous))⟩
  have hamp := SemitopologicalAddGroup.amplification ConeGroup
    ConeGroup.separatesPoints_continuous
    (WeakReal.isAddTychonoffReflection ConeGroup.separatesPoints_continuous)
    ConeGroup.not_firstCountableTopology_weakReal
  rcases hamp with ⟨_, _, _, _, hreg, htych, hbij, _, _, hnet, hnw, hnot_H, hF_eq, hnot_Z, _, _⟩
  have hSCSG : SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSG H ℝ :=
    SemitopologicalAddGroup.isSpaceFactorizable_of_self ⟨inferInstance, inferInstance⟩ ℝ
  have hSCQG : SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCQG H ℝ :=
    SemitopologicalAddGroup.isSpaceFactorizable_of_self
      ⟨inferInstance, inferInstance, inferInstance⟩ ℝ
  have hnot_FCSGReg_H :
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGReg H ℝ := by
    intro hfac
    have hcoe_cont : Continuous (fun z : H ↦ (F z : ℝ)) :=
      continuous_subtype_val.comp F.continuous
    rcases hfac (fun z : H ↦ (F z : ℝ)) hcoe_cont with
      ⟨L, _, tL, ⟨hL_sep, hL_fc, hL_t3⟩, p, h, hpc, hps, hhc, heq⟩
    let _ : TopologicalSpace L := tL
    have _ : SeparatelyContinuousAdd L := hL_sep
    have _ : FirstCountableTopology L := hL_fc
    have _ : T3Space L := hL_t3
    rcases SemitopologicalGroup.exists_continuousMap_Icc_comp_of_coe_eq F hhc heq with
      ⟨h', hh'⟩
    exact hnot_H L p h' hpc hh'
  have hnot_FCSG_Z :
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG Z ℝ := by
    intro hfac
    have hcoe_cont : Continuous (fun z : Z ↦ (Fbar z : ℝ)) :=
      continuous_subtype_val.comp Fbar.continuous
    rcases hfac (fun z : Z ↦ (Fbar z : ℝ)) hcoe_cont with
      ⟨L, _, tL, ⟨hL_sep, hL_fc⟩, p, h, hpc, hps, hhc, heq⟩
    let _ : TopologicalSpace L := tL
    have _ : SeparatelyContinuousAdd L := hL_sep
    have _ : FirstCountableTopology L := hL_fc
    rcases SemitopologicalGroup.exists_continuousMap_Icc_comp_of_coe_eq Fbar hhc heq with
      ⟨h', hh'⟩
    exact hnot_Z L p h' hpc hh'
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    r, F, Fbar, hreg, htych, hbij, hnet, hnw, hnot_H, hF_eq, hnot_Z,
    hSCSG, hSCQG, hnot_FCSGReg_H, ?_, ?_⟩
  · intro Z_reg _ _ r_reg hr_reg hfac_reg
    let e : Z_reg ≃ₜ+ Z := hr_reg.continuousAddEquiv hreg
    exact hnot_FCSG_Z ((ContinuousAddEquiv.isSpaceFactorizable_iff e (X := ℝ)).mp hfac_reg)
  · intro Z_tych _ _ r_tych hr_tych hfac_tych
    let e : Z_tych ≃ₜ+ Z := hr_tych.continuousAddEquiv htych
    exact hnot_FCSG_Z ((ContinuousAddEquiv.isSpaceFactorizable_iff e (X := ℝ)).mp hfac_tych)

/-- **Theorem 3.5 (, multiplicative form)**:
Multiplicative counterpart via `Multiplicative AmplificationGroup`. -/
theorem exists_semiregular_quasitopological_factorization_obstruction_mul :
    ∃ (H : Type) (_ : CommGroup H) (_ : TopologicalSpace H)
      (_ : SeparatelyContinuousMul H) (_ : ContinuousInv H)
      (_ : T2Space H) (_ : SecondCountableTopology H) (_ : IsSemiregularSpace H)
      (Z : Type) (_ : CommGroup Z) (_ : TopologicalSpace Z)
      (_ : SeparatelyContinuousMul Z) (_ : ContinuousInv Z) (_ : T35Space Z)
      (r : H →* Z),
      IsRegularReflection H Z r ∧ IsTychonoffReflection H Z r ∧
      Function.Bijective r ∧
      (∃ 𝒩 : Set (Set Z), 𝒩.Countable ∧ IsTopologicalNetwork 𝒩) ∧
      networkWeight Z ≤ Cardinal.aleph0 ∧
      SemitopologicalGroup.IsSpaceFactorizable SemitopologicalGroup.IsSCSG H ℝ ∧
      SemitopologicalGroup.IsSpaceFactorizable SemitopologicalGroup.IsSCQG H ℝ ∧
      ¬ SemitopologicalGroup.IsSpaceFactorizable SemitopologicalGroup.IsFCSGReg H ℝ ∧
      (∀ (Z_reg : Type) [Group Z_reg] [TopologicalSpace Z_reg] {r_reg : H →* Z_reg},
        IsRegularReflection H Z_reg r_reg →
          ¬ SemitopologicalGroup.IsSpaceFactorizable SemitopologicalGroup.IsFCSG Z_reg ℝ) ∧
      (∀ (Z_tych : Type) [Group Z_tych] [TopologicalSpace Z_tych] {r_tych : H →* Z_tych},
        IsTychonoffReflection H Z_tych r_tych →
          ¬ SemitopologicalGroup.IsSpaceFactorizable SemitopologicalGroup.IsFCSG Z_tych ℝ) := by
  rcases exists_semiregular_quasitopological_factorization_obstruction with
    ⟨H, hGrp, hTop, hSep, hNeg, hT2, hSC, hSR,
      Z, hGrpZ, hTopZ, hSepZ, hNegZ, hT35Z, r, _, _,
      hreg, htych, hbij, hnet, hnw, _, _, _,
      hSCSG, hSCQG, hnot_FCSGReg_H, hnot_reg, hnot_tych⟩
  let _ : AddCommGroup H := hGrp
  let _ : TopologicalSpace H := hTop
  have _ : SeparatelyContinuousAdd H := hSep
  have _ : ContinuousNeg H := hNeg
  have _ : T2Space H := hT2
  have _ : SecondCountableTopology H := hSC
  have _ : IsSemiregularSpace H := hSR
  let _ : AddCommGroup Z := hGrpZ
  let _ : TopologicalSpace Z := hTopZ
  have _ : SeparatelyContinuousAdd Z := hSepZ
  have _ : ContinuousNeg Z := hNegZ
  have _ : T35Space Z := hT35Z
  let _ : TopologicalSpace (Multiplicative H) := hTop
  have _ : SeparatelyContinuousMul (Multiplicative H) :=
    { continuous_const_mul := fun {a} ↦ continuous_const_add (Multiplicative.toAdd a)
      continuous_mul_const := fun {a} ↦ continuous_add_const (Multiplicative.toAdd a) }
  have _ : ContinuousInv (Multiplicative H) := ⟨continuous_neg (G := H)⟩
  have _ : T2Space (Multiplicative H) := hT2
  have _ : SecondCountableTopology (Multiplicative H) := hSC
  have _ : IsSemiregularSpace (Multiplicative H) := hSR
  let _ : TopologicalSpace (Multiplicative Z) := hTopZ
  have _ : SeparatelyContinuousMul (Multiplicative Z) :=
    { continuous_const_mul := fun {a} ↦ continuous_const_add (Multiplicative.toAdd a)
      continuous_mul_const := fun {a} ↦ continuous_add_const (Multiplicative.toAdd a) }
  have _ : ContinuousInv (Multiplicative Z) := ⟨continuous_neg (G := Z)⟩
  have _ : T35Space (Multiplicative Z) := hT35Z
  refine ⟨Multiplicative H, inferInstance, hTop, inferInstance, inferInstance,
    hT2, hSC, hSR,
    Multiplicative Z, inferInstance, hTopZ, inferInstance, inferInstance, hT35Z,
    r.toMultiplicative,
    ⟨hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩,
    ⟨htych.1, htych.2.1, htych.2.2.1, htych.2.2.2⟩,
    hbij, hnet, hnw,
    SemitopologicalGroup.isSpaceFactorizable_of_self ⟨inferInstance, inferInstance⟩ ℝ,
    SemitopologicalGroup.isSpaceFactorizable_of_self
      ⟨inferInstance, inferInstance, inferInstance⟩ ℝ,
    fun hfac ↦ hnot_FCSGReg_H fun f hf ↦ by
      rcases hfac f hf with ⟨L, _, tL, ⟨hL_sep, hL_fc, hL_t3⟩, p, h, hpc, hps, hhc, heq⟩
      let _ : TopologicalSpace (Additive L) := tL
      have _ : SeparatelyContinuousAdd (Additive L) :=
        { continuous_const_add := fun {a} ↦ @continuous_const_mul L tL _ hL_sep (Additive.toMul a)
          continuous_add_const := fun {a} ↦ @continuous_mul_const L tL _ hL_sep (Additive.toMul a) }
      have _ : FirstCountableTopology (Additive L) := hL_fc
      have _ : T3Space (Additive L) := hL_t3
      exact ⟨Additive L, inferInstance, tL, ⟨inferInstance, inferInstance, inferInstance⟩,
        p.toAdditive, h, hpc, hps, hhc, heq⟩,
    ?_, ?_⟩
  · intro Z_reg _ _ r_reg hr_reg hfac_reg
    let _ : TopologicalSpace (Additive Z_reg) := ‹TopologicalSpace Z_reg›
    refine hnot_reg (Additive Z_reg) (r_reg := r_reg.toAdditive)
      ⟨hr_reg.1, hr_reg.2.1, hr_reg.2.2.1, hr_reg.2.2.2⟩ fun f hf ↦ ?_
    rcases hfac_reg f hf with ⟨L, _, tL, ⟨hL_sep, hL_fc⟩, p, h, hpc, hps, hhc, heq⟩
    let _ : TopologicalSpace (Additive L) := tL
    have _ : SeparatelyContinuousAdd (Additive L) :=
      { continuous_const_add := fun {a} ↦ @continuous_const_mul L tL _ hL_sep (Additive.toMul a)
        continuous_add_const := fun {a} ↦ @continuous_mul_const L tL _ hL_sep (Additive.toMul a) }
    have _ : FirstCountableTopology (Additive L) := hL_fc
    exact ⟨Additive L, inferInstance, tL, ⟨inferInstance, inferInstance⟩,
      p.toAdditive, h, hpc, hps, hhc, heq⟩
  · intro Z_tych _ _ r_tych hr_tych hfac_tych
    let _ : TopologicalSpace (Additive Z_tych) := ‹TopologicalSpace Z_tych›
    refine hnot_tych (Additive Z_tych) (r_tych := r_tych.toAdditive)
      ⟨hr_tych.1, hr_tych.2.1, hr_tych.2.2.1, hr_tych.2.2.2⟩ fun f hf ↦ ?_
    rcases hfac_tych f hf with ⟨L, _, tL, ⟨hL_sep, hL_fc⟩, p, h, hpc, hps, hhc, heq⟩
    let _ : TopologicalSpace (Additive L) := tL
    have _ : SeparatelyContinuousAdd (Additive L) :=
      { continuous_const_add := fun {a} ↦ @continuous_const_mul L tL _ hL_sep (Additive.toMul a)
        continuous_add_const := fun {a} ↦ @continuous_mul_const L tL _ hL_sep (Additive.toMul a) }
    have _ : FirstCountableTopology (Additive L) := hL_fc
    exact ⟨Additive L, inferInstance, tL, ⟨inferInstance, inferInstance⟩,
      p.toAdditive, h, hpc, hps, hhc, heq⟩

/-- **Remark 3.6**:
The group $H = \mathrm{AmplificationGroup}$ (and `Multiplicative AmplificationGroup`) resolves
Tkachenko's Questions 1, 2, 3, and 4 (Problems 6.1, 6.2, 6.4, and 6.5 of Tkachenko 2026)
negatively, even for a second-countable, Hausdorff, semiregular quasitopological abelian group:
- **Question 1 (Problem 6.1)**: $H$ is $(\mathbb{R}, \mathbb{SCSG})$-factorizable, yet neither
  $\mathrm{Reg}(H)$ nor $\mathrm{Tych}(H)$ is $(\mathbb{R}, \mathbb{SCSG})$-factorizable.
- **Question 2 (Problem 6.2)**: $H$ is $(\mathbb{R}, \mathbb{FCSG})$-factorizable, yet neither
  $\mathrm{Reg}(H)$ nor $\mathrm{Tych}(H)$ is $(\mathbb{R}, \mathbb{FCSG})$-factorizable.
- **Question 3 (Problem 6.4)**: $H$ is $(\mathbb{R}, \mathbb{SCSG})$-factorizable, yet $H$ is not
  $(\mathbb{R}, \mathbb{SCSG}_r)$-factorizable.
- **Question 4 (Problem 6.5)**: $H$ is $(\mathbb{R}, \mathbb{FCSG})$-factorizable, yet $H$ is
  neither $(\mathbb{R}, \mathbb{FCSG}_r)$-factorizable nor
  $(\mathbb{R}, \mathbb{FCSG}_t)$-factorizable. -/
theorem answers_tkachenko_questions_1_to_4 :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : TopologicalSpace H)
      (_ : SeparatelyContinuousAdd H) (_ : ContinuousNeg H)
      (_ : T2Space H) (_ : SecondCountableTopology H) (_ : IsSemiregularSpace H),
      SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSG H ℝ ∧
      SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG H ℝ ∧
      (∀ (Z_reg : Type) [AddGroup Z_reg] [TopologicalSpace Z_reg] {r_reg : H →+ Z_reg},
        IsAddRegularReflection H Z_reg r_reg →
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSG Z_reg ℝ ∧
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG Z_reg ℝ) ∧
      (∀ (Z_tych : Type) [AddGroup Z_tych] [TopologicalSpace Z_tych] {r_tych : H →+ Z_tych},
        IsAddTychonoffReflection H Z_tych r_tych →
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSG Z_tych ℝ ∧
          ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG Z_tych ℝ) ∧
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSGReg H ℝ ∧
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGReg H ℝ ∧
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGTych H ℝ := by
  rcases exists_semiregular_quasitopological_factorization_obstruction with
    ⟨H, hGrp, hTop, hSep, hNeg, hT2, hSC, hSR,
      Z, _, tZ, _, _, _, r, _, _, _, _, _, _, _, _, _, _,
      hSCSG, hSCQG, hFCSGReg_not, hZreg_not, hZtych_not⟩
  let _ : AddCommGroup H := hGrp
  let _ : TopologicalSpace H := hTop
  have _ : SeparatelyContinuousAdd H := hSep
  have _ : ContinuousNeg H := hNeg
  have _ : T2Space H := hT2
  have _ : SecondCountableTopology H := hSC
  have _ : IsSemiregularSpace H := hSR
  have hFCSG : SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSG H ℝ :=
    hSCSG.mono fun _ _ _ h ↦ h.isFCSG
  have hSCSGReg_not :
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSGReg H ℝ :=
    fun h ↦ hFCSGReg_not (h.mono fun _ _ _ h' ↦ h'.isFCSGReg)
  have hFCSGTych_not :
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGTych H ℝ :=
    fun h ↦ hFCSGReg_not (h.mono fun _ _ _ h' ↦ h'.isFCSGReg)
  refine ⟨H, hGrp, hTop, hSep, hNeg, hT2, hSC, hSR, hSCSG, hFCSG,
    fun Z_reg _ _ r_reg hr_reg ↦
      ⟨fun h ↦ hZreg_not Z_reg hr_reg (h.mono fun _ _ _ h' ↦ h'.isFCSG),
       hZreg_not Z_reg hr_reg⟩,
    fun Z_tych _ _ r_tych hr_tych ↦
      ⟨fun h ↦ hZtych_not Z_tych hr_tych (h.mono fun _ _ _ h' ↦ h'.isFCSG),
       hZtych_not Z_tych hr_tych⟩,
    hSCSGReg_not, hFCSGReg_not, hFCSGTych_not⟩

/-- **Remark 3.7**:
The group $H$ of Theorem 3.5 is a second-countable, Hausdorff, semiregular quasitopological
(hence semitopological) abelian group that is neither $(\mathbb{R}, \mathbb{FCSG}_r)$-factorizable
nor $(\mathbb{R}, \mathbb{SCSG}_r)$-factorizable, providing a counterexample to the
semitopological and quasitopological assertions in Peng–Wang (2025, Theorem 4.2 and
Proposition 4.20). -/
theorem peng_wang_counterexample :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : TopologicalSpace H)
      (_ : SeparatelyContinuousAdd H) (_ : ContinuousNeg H)
      (_ : T2Space H) (_ : SecondCountableTopology H) (_ : IsSemiregularSpace H),
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsFCSGReg H ℝ ∧
      ¬ SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCSGReg H ℝ := by
  rcases answers_tkachenko_questions_1_to_4 with
    ⟨H, hGrp, hTop, hSep, hNeg, hT2, hSC, hSR, _, _, _, _, hSCSGReg_not, hFCSGReg_not, _⟩
  exact ⟨H, hGrp, hTop, hSep, hNeg, hT2, hSC, hSR, hFCSGReg_not, hSCSGReg_not⟩

end MainFactorizationObstruction

section ConeGroupFactorizationCorollary

namespace ConeGroup

/-- **Corollary 4.7** (`factorizable-semitopological-groups.tex`, lines 1047–1050):
For the cone quasitopological group $G = (\mathbb{Q}^2, \tau)$, $G$ and every regular reflection
$\mathrm{Reg}(G)$ and Tychonoff reflection $\mathrm{Tych}(G)$ are all
$(\mathbb{R}, \mathbb{SCQG}_t)$-factorizable (and $(X, \mathbb{SCQG}_t)$-factorizable for every
separable metrizable space $X$). -/
theorem isSpaceFactorizable_real_isSCQGTych_self_and_reflections :
    SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCQGTych ConeGroup ℝ ∧
      (∀ (Y_reg : Type) [AddCommGroup Y_reg] [TopologicalSpace Y_reg] {q_reg : ConeGroup →+ Y_reg},
        IsAddRegularReflection ConeGroup Y_reg q_reg →
          SemitopologicalAddGroup.IsSpaceFactorizable SemitopologicalAddGroup.IsSCQGTych Y_reg ℝ) ∧
      (∀ (Y_tych : Type) [AddCommGroup Y_tych] [TopologicalSpace Y_tych]
        {q_tych : ConeGroup →+ Y_tych},
        IsAddTychonoffReflection ConeGroup Y_tych q_tych →
          SemitopologicalAddGroup.IsSpaceFactorizable
            SemitopologicalAddGroup.IsSCQGTych Y_tych ℝ) := by
  have hY : SemitopologicalAddGroup.IsSpaceFactorizable
      SemitopologicalAddGroup.IsSCQGTych (WeakReal ConeGroup) ℝ :=
    SemitopologicalAddGroup.isSpaceFactorizable_real_isSCQGTych_of_countable (WeakReal ConeGroup)
  have hreg0 := WeakReal.isAddRegularReflection_of_lindelofSpace separatesPoints_continuous
  have htych0 := WeakReal.isAddTychonoffReflection separatesPoints_continuous
  refine ⟨SemitopologicalAddGroup.isSpaceFactorizable_real_isSCQGTych_of_countable ConeGroup,
    fun Y_reg _ _ q_reg hreg ↦ ?_,
    fun Y_tych _ _ q_tych htych ↦ ?_⟩
  · let e : Y_reg ≃ₜ+ WeakReal ConeGroup := hreg.continuousAddEquiv hreg0
    exact (ContinuousAddEquiv.isSpaceFactorizable_iff e (X := ℝ)).mpr hY
  · let e : Y_tych ≃ₜ+ WeakReal ConeGroup := htych.continuousAddEquiv htych0
    exact (ContinuousAddEquiv.isSpaceFactorizable_iff e (X := ℝ)).mpr hY

end ConeGroup

end ConeGroupFactorizationCorollary

end Papers.arxiv_2610_15385
