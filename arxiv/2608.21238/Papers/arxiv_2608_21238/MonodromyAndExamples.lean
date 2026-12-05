module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas P. Braun, Oscar Lewis, Matteo
   Sacchi, Sakura Schafer-Nameki, "$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers",
   arXiv:2608.21238 (v1), https://arxiv.org/abs/2608.21238v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2608_21238.Lattice
public import Papers.arxiv_2608_21238.PrepotentialAndWeights
public import Papers.arxiv_2608_21238.Automorphisms

/-!
# Flux-Torus Monodromy Theorem, Flavor Lattice Isometries, IR Duality, and KK Shifts

Formalizes Sections 5.3–5.8, Section 6, and Appendix A of Braun, Lewis, Sacchi, and
Schäfer-Nameki, *$G_2$-Manifolds from 4d $\mathcal{N}=1$ Quivers* (`arXiv:2608.21238v1`) under
standard Lean axioms:
- Invariance of $F, E$ and $R_+^{\mathrm{aff}}$ under $\Lambda_{D_8}$ Weyl reflections,
  counterexample $\hat{\alpha}_2 \neq w_\beta(\alpha_1)$ for single reflections, and transitivity
  of `d8NonA7WeylSubgroup` on $R_+^{\mathrm{aff}}$ ($128$ roots) and $R_+$ ($64$ roots).
- The main monodromy theorem (`theorem_5_1_flux_monodromy`, `evenFluxMonodromyHom`, geometric
  generation, $R_+ \cup R_-$ root-product decomposition, $\mathcal{F}^\perp \cap \Lambda_{E_8}$
  fixed locus, uniqueness via $N$, and infinite order of non-zero monodromies).
- Examples $\mathcal{F}_{4,3,2,1}$, $(\mu_s\mu_{t,4}\mu_s\mu_{t,n})^2 = \mathcal{M}[\mathcal{F}_n]$,
  and canonical `TauCeti.IntegralLattice.Isometry` equivalences with $E_7$, $E_6 \oplus A_1$,
  $D_7$, and $E_7$, plus geometric IR / Seiberg duality and KK-mode / fugacity shifts.

## Main declarations

- `Papers.arxiv_2608_21238.not_exists_weylReflection_alpha1_eq_hatAlpha2`,
  `d8NonA7_not_mem_e8Submodule_counterexample`, `exists_d8NonA7WeylSubgroup_map_alpha1_eq`,
  `exists_e8D8NonA7WeylSubgroup_map_alpha1_eq`
- `Papers.arxiv_2608_21238.evenFluxMonodromyHom`, `theorem_5_1_flux_monodromy`,
  `fluxMonodromy_ne_one_and_not_isOfFinOrder`
- `Papers.arxiv_2608_21238.invFlavor4IsometryE7`, `invFlavor3IsometryE6AddA1`,
  `invFlavor2IsometryD7`, `invFlavor1IsometryE7`
- `Papers.arxiv_2608_21238.seibergDuality_flux_and_monodromy`,
  `kkShift_fugacity_agrees_with_monodromy`

## Source correspondence

- `G2-SCFT.tex` `\label{eq:fluxformula_general}`, `\label{eq: homomorphism property}`
  (Sections 5.3–5.7, Section 6)
- `G2-SCFT.tex` `\label{eq: Seiberg duality for flux maps}`,
  `\label{eq: Local geometric Seiberg}` (Section 5.8)
- `G2-SCFT.tex` `\label{eq:app-flux-pairing}`, `\label{eq:idEf}` (Appendix A)

## Formalization notes

- Section 5.5 Footnote 8 and lines 4569/4656: single $w_\beta(\alpha_1)$ misses $\hat{\alpha}_2$
  (`not_exists_weylReflection_alpha1_eq_hatAlpha2`), and lines 4569/4656 omit $\beta \in
  \Lambda_{E_8}$, though $F - M_1 - M_2 \in \Lambda_{D_8} \setminus \Lambda_{A_7}$ fails
  $\Lambda_{E_8}$ (`d8NonA7_not_mem_e8Submodule_counterexample`). The full $\Lambda_{D_8} \setminus
  \Lambda_{A_7}$ subgroup acts on $R_+^{\mathrm{aff}}$ (`exists_d8NonA7WeylSubgroup_map_alpha1_eq`),
  while its $\Lambda_{E_8}$ part acts on $R_+$ (`exists_e8D8NonA7WeylSubgroup_map_alpha1_eq`).
-/

public section
namespace Papers.arxiv_2608_21238
open scoped BigOperators
open TauCeti IntegralLattice

/-! ### 0. Internal Lattice and Stacking Bridges -/

theorem e8SimpleRoot_mem (i : Fin 8) : e8SimpleRoot i ∈ e8Submodule :=
  coe_e8SimpleRootBasis i ▸ (e8SimpleRootBasis i).2
private theorem zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by revert b; decide
private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide
private theorem dp9_form_symm (u v : Fin 10 → ℚ) :
    dp9Lattice.form u v = dp9Lattice.form v u := by
  rw [dp9Lattice_form_apply, dp9Lattice_form_apply]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
private theorem integralNorm_zsmul_eq (m : ℤ) (x : dp9Lattice) :
    dp9Lattice.integralNorm (m • x) = m ^ 2 * dp9Lattice.integralNorm x := by
  simp only [dp9Lattice_integralNorm_apply, map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id,
    Fin.sum_univ_eight]; ring
private theorem dp9Coord_eq_of_parts {x y : dp9Lattice}
    (h0 : dp9Coord x 0 = dp9Coord y 0) (h1 : dp9Coord x 1 = dp9Coord y 1)
    (hm : ∀ i : Fin 8, dp9Coord x (Fin.natAdd 2 i) = dp9Coord y (Fin.natAdd 2 i)) : x = y :=
  dp9Coord.injective <| funext fun
    | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => hm 0 | ⟨3, _⟩ => hm 1 | ⟨4, _⟩ => hm 2
    | ⟨5, _⟩ => hm 3 | ⟨6, _⟩ => hm 4 | ⟨7, _⟩ => hm 5 | ⟨8, _⟩ => hm 6 | ⟨9, _⟩ => hm 7
    | ⟨_ + 10, hk⟩ => absurd hk (by omega)
private theorem dp9Isom_eq_of_basis {f g : Isometry dp9Lattice dp9Lattice}
    (hF : f.carrierEquiv rulingFiber = g.carrierEquiv rulingFiber)
    (hS : f.carrierEquiv rulingSection = g.carrierEquiv rulingSection)
    (hM : ∀ i : Fin 8, f.carrierEquiv (matterCurve i) = g.carrierEquiv (matterCurve i)) :
    f = g := by
  apply dp9Isom_ext; intro x; rw [eq_ruling_matter_comb x]
  simp only [LinearEquiv.map_add, map_zsmul, map_sum, hF, hS, hM]
theorem wallComp_eq_mul (f g : Isometry dp9Lattice dp9Lattice) : wallComp f g = g * f := by
  apply dp9Isom_ext; intro x; simp

/-- Ordered left-to-right stacking product $\mu_1 \cdots \mu_k$ of domain-wall isometries. -/
noncomputable def wallStack : List (Isometry dp9Lattice dp9Lattice) →
    Isometry dp9Lattice dp9Lattice
  | [] => 1 | [f] => f | f :: g :: fs => wallComp f (wallStack (g :: fs))
@[simp] theorem wallStack_nil : wallStack [] = 1 := by rfl
@[simp] theorem wallStack_singleton (f : Isometry dp9Lattice dp9Lattice) :
    wallStack [f] = f := by rfl
@[simp] theorem wallStack_cons_cons (f g : Isometry dp9Lattice dp9Lattice)
    (fs : List (Isometry dp9Lattice dp9Lattice)) :
    wallStack (f :: g :: fs) = wallComp f (wallStack (g :: fs)) := by rfl

private theorem affineRootPlusOfVec_eq (v : evenBitVectors) :
    affineRootPlusOfVec v = rulingSection + (bitHalfWeight v - 1) • rulingFiber -
      ∑ i : Fin 8, bitVal (v.1 i) • matterCurve i := by
  have hact := congrArg (fun f ↦ f.carrierEquiv rulingFiber)
    (weylReflection_eq_muTVec_muS_muTVec v).1
  rw [weylReflection_carrierEquiv_apply,
    ((mem_affineRootPlus_iff _).mp (affineRootPlusOfVec_mem v)).2.2, one_smul] at hact
  simp only [dp9Isom_mul_carrierEquiv, muTVec_carrierEquiv_rulingFiber,
    muS_carrierEquiv_rulingFiber, muTVec_carrierEquiv_rulingSection] at hact
  calc affineRootPlusOfVec v = (rulingFiber + affineRootPlusOfVec v) - rulingFiber := by abel
    _ = _ := by rw [hact, sub_smul, one_smul]; abel
private theorem exists_evenBitVectors_of_mem_affineRootPlus {r : dp9Lattice}
    (hr : r ∈ affineRootPlus) : ∃ v : evenBitVectors, r = affineRootPlusOfVec v := by
  let g (v : evenBitVectors) : evenBitVectors :=
    affineRootPlusEquiv.symm ⟨affineRootPlusOfVec v, affineRootPlusOfVec_mem v⟩
  have hinj : Function.Injective g := fun u v huv ↦ by
    have heq : affineRootPlusOfVec u = affineRootPlusOfVec v :=
      congrArg Subtype.val (affineRootPlusEquiv.symm.injective huv)
    refine (weylReflection_eq_muTVec_muS_muTVec v).2 u ?_
    rw [← (weylReflection_eq_muTVec_muS_muTVec u).1, ← (weylReflection_eq_muTVec_muS_muTVec v).1]
    apply dp9Isom_ext; intro x
    rw [weylReflection_carrierEquiv_apply, weylReflection_carrierEquiv_apply, heq]
  obtain ⟨v, hv⟩ := Finite.surjective_of_injective hinj (affineRootPlusEquiv.symm ⟨r, hr⟩)
  exact ⟨v, (congrArg Subtype.val (affineRootPlusEquiv.symm.injective hv)).symm⟩

/-- The prefix binary octet $(1^{2n}, 0^{8-2n}) \in \mathcal{S}$ for $n \in \{0,1,2,3,4\}$. -/
def prefixOctet (n : Fin 5) : evenBitVectors :=
  ⟨fun i ↦ if i.val < 2 * n.val then 1 else 0, by revert n; decide⟩
@[simp] theorem prefixOctet_apply (n : Fin 5) (i : Fin 8) :
    (prefixOctet n).1 i = if i.val < 2 * n.val then 1 else 0 := by rfl
@[simp] theorem bitHalfWeight_prefixOctet (n : Fin 5) :
    bitHalfWeight (prefixOctet n) = n.val := by
  have h2 := two_mul_bitHalfWeight (prefixOctet n)
  have hs : ∑ i : Fin 8, bitVal ((prefixOctet n).1 i) = 2 * (n.val : ℤ) := by
    fin_cases n <;> simp [Fin.sum_univ_eight]
  omega
/-- The complementary binary octet $(0^{2n}, 1^{8-2n}) \in \mathcal{S}$. -/
def complementOctet (n : Fin 5) : evenBitVectors := prefixOctet 4 + prefixOctet n
@[simp] theorem complementOctet_apply (n : Fin 5) (i : Fin 8) :
    (complementOctet n).1 i = if i.val < 2 * n.val then 0 else 1 := by
  fin_cases n <;> fin_cases i <;> decide
@[simp] theorem bitHalfWeight_complementOctet (n : Fin 5) :
    bitHalfWeight (complementOctet n) = 4 - (n.val : ℤ) := by
  have h2 := two_mul_bitHalfWeight (complementOctet n)
  have hs : ∑ i : Fin 8, bitVal ((complementOctet n).1 i) = 2 * (4 - (n.val : ℤ)) := by
    fin_cases n <;> simp [Fin.sum_univ_eight]
  omega

private theorem curveVolume_kahlerClass_zero (mlambda : ℝ) (m : Fin 8 → ℝ) (X : dp9Lattice) :
    curveVolume (kahlerClass 0 mlambda m) X =
      mlambda * (dp9Coord X 1 : ℝ) - ∑ i : Fin 8, m i * (dp9Coord X (Fin.natAdd 2 i) : ℝ) := by
  simp only [curveVolume_def, realIntersection_def, kahlerClass_apply, toRealClass_apply,
    Fin.sum_univ_eight]; norm_num
private theorem muTN_eq_muTVec_prefixOctet (n : Fin 5) : muTN n = muTVec (prefixOctet n) := by
  set f := muTN n; set g := muTVec (prefixOctet n)
  have hvol : ∀ (ml : ℝ) (m : Fin 8 → ℝ) (C : dp9Lattice),
      curveVolume (kahlerClass 0 ml m) (f.carrierEquiv C) =
        curveVolume (kahlerClass 0 ml m) (g.carrierEquiv C) := fun ml m C ↦ by
    rw [← curveVolume_kahlerClass_mixedGluing_eq_muTN n 0 ml m C]
    conv_rhs => rw [eq_ruling_matter_comb C]
    simp only [g, map_add, map_zsmul, map_sum, muTVec_carrierEquiv_rulingFiber,
      muTVec_carrierEquiv_rulingSection, bitHalfWeight_prefixOctet,
      muTVec_carrierEquiv_matterCurve]
    rw [curveVolume_kahlerClass_zero, curveVolume_kahlerClass_zero]
    fin_cases n <;> simp [Finset.sum_filter, Fin.sum_univ_eight] <;> ring
  have hc1 : ∀ C, dp9Coord (f.carrierEquiv C) 1 = dp9Coord (g.carrierEquiv C) 1 := fun C ↦ by
    have h := hvol 1 0 C; rw [curveVolume_kahlerClass_zero, curveVolume_kahlerClass_zero] at h
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, one_mul] at h
    exact_mod_cast h
  have hcm : ∀ C (i : Fin 8), dp9Coord (f.carrierEquiv C) (Fin.natAdd 2 i) =
      dp9Coord (g.carrierEquiv C) (Fin.natAdd 2 i) := fun C i ↦ by
    have h := hvol 0 (Pi.single i (-1)) C
    rw [curveVolume_kahlerClass_zero, curveVolume_kahlerClass_zero] at h
    simp only [zero_mul, zero_sub, Pi.single_apply, ite_mul, neg_mul, one_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_neg] at h; exact_mod_cast h
  have hS1 : dp9Coord (g.carrierEquiv rulingSection) 1 = 1 := by
    simp [g, muTVec_carrierEquiv_rulingSection, Fin.sum_univ_eight]
  have hS_eq : f.carrierEquiv rulingSection = g.carrierEquiv rulingSection := by
    refine dp9Coord_eq_of_parts ?_ (hc1 rulingSection) (hcm rulingSection)
    have hnf : dp9Lattice.integralNorm (f.carrierEquiv rulingSection) = 0 := by
      rw [integralNorm_apply, f.carrierEquiv_map_integralForm, integralForm_rulingSection_self]
    have hng : dp9Lattice.integralNorm (g.carrierEquiv rulingSection) = 0 := by
      rw [integralNorm_apply, g.carrierEquiv_map_integralForm, integralForm_rulingSection_self]
    rw [dp9Lattice_integralNorm_apply, hc1 rulingSection, hS1] at hnf
    rw [dp9Lattice_integralNorm_apply, hS1] at hng
    simp only [hcm rulingSection] at hnf; linarith
  apply dp9Isom_ext; intro C; refine dp9Coord_eq_of_parts ?_ (hc1 C) (hcm C)
  have hp : dp9Lattice.integralForm (f.carrierEquiv C) (f.carrierEquiv rulingSection) =
      dp9Lattice.integralForm (g.carrierEquiv C) (g.carrierEquiv rulingSection) := by
    rw [f.carrierEquiv_map_integralForm, g.carrierEquiv_map_integralForm]
  rw [hS_eq, dp9Lattice_integralForm_apply, dp9Lattice_integralForm_apply, hc1 C, hS1] at hp
  simp only [hcm C] at hp; linarith
private theorem fluxMonodromy_eq_eichlerTransvection (g : dp9Lattice)
    (hg : g ∈ affineE8Submodule) :
    fluxMonodromy g hg = eichlerTransvection integralNorm_ellipticFiber
      ⟨-g, mem_evenOrthogonal_ellipticFiber_of_mem_affineE8 (affineE8Submodule.neg_mem hg)⟩ := by
  apply dp9Isom_ext; intro x
  rw [fluxMonodromy_carrierEquiv_apply, eichlerTransvection_carrierEquiv_apply]
  simp only [map_neg, integralNorm_neg, dp9Lattice.isSymm_integralForm.eq x ellipticFiber,
    dp9Lattice.isSymm_integralForm.eq x g, smul_neg, neg_smul]; abel

/-! ### 1. Section 5.5: Weyl Reflections, Counterexample, and Transitivity -/

theorem weylReflection_d8_fixes_fibers {b : dp9Lattice} (hb : b ∈ d8Submodule)
    (hnorm : dp9Lattice.integralNorm b = -2) :
    (weylReflection b hnorm).carrierEquiv rulingFiber = rulingFiber ∧
      (weylReflection b hnorm).carrierEquiv ellipticFiber = ellipticFiber := by
  obtain ⟨hE, hF⟩ := (mem_d8Submodule_iff b).mp hb
  simp [weylReflection_carrierEquiv_apply, hE, hF]
theorem weylReflection_d8_maps_affineRootPlus {b : dp9Lattice} (hb : b ∈ d8Submodule)
    (hnorm : dp9Lattice.integralNorm b = -2) {r : dp9Lattice} (hr : r ∈ affineRootPlus) :
    (weylReflection b hnorm).carrierEquiv r ∈ affineRootPlus := by
  obtain ⟨hF_fix, hE_fix⟩ := weylReflection_d8_fixes_fibers hb hnorm
  obtain ⟨hrE, hrn, hrF⟩ := (mem_affineRootPlus_iff r).mp hr
  rw [mem_affineRootPlus_iff, mem_affineE8Submodule_iff]
  exact ⟨by rw [← hE_fix, (weylReflection b hnorm).carrierEquiv_map_integralForm]
            exact (mem_affineE8Submodule_iff r).mp hrE,
    by rw [integralNorm_apply, (weylReflection b hnorm).carrierEquiv_map_integralForm,
          ← integralNorm_apply, hrn],
    by rw [← hF_fix, (weylReflection b hnorm).carrierEquiv_map_integralForm, hrF]⟩
theorem weylReflection_d8_e8_maps_e8RootPlus {b : dp9Lattice} (hb : b ∈ d8Submodule)
    (hbE8 : b ∈ e8Submodule) (hnorm : dp9Lattice.integralNorm b = -2)
    {r : dp9Lattice} (hr : r ∈ e8RootPlus) :
    (weylReflection b hnorm).carrierEquiv r ∈ e8RootPlus := by
  obtain ⟨hrE8, hrn, hrF⟩ := (mem_e8RootPlus_iff r).mp hr
  obtain ⟨_, hn', hF'⟩ := (mem_affineRootPlus_iff _).mp (weylReflection_d8_maps_affineRootPlus
    hb hnorm ((mem_affineRootPlus_iff r).mpr ⟨e8Submodule_le_affineE8Submodule hrE8, hrn, hrF⟩))
  rw [mem_e8RootPlus_iff]; refine ⟨?_, hn', hF'⟩; rw [weylReflection_carrierEquiv_apply]
  exact e8Submodule.add_mem hrE8 (e8Submodule.smul_mem _ hbE8)

/-- Positive $E_8$ root $\hat{\alpha}_2 = \Sigma + F - \sum_{i=5}^8 M_i$. -/
noncomputable def hatAlpha2 : dp9Lattice :=
  rulingSection + rulingFiber - (matterCurve 4 + matterCurve 5 + matterCurve 6 + matterCurve 7)
theorem hatAlpha2_mem_e8RootPlus : hatAlpha2 ∈ e8RootPlus := by
  rw [mem_e8RootPlus_iff, mem_e8Submodule_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [hatAlpha2, dp9Lattice_integralForm_apply, dp9Lattice_integralNorm_apply,
      Fin.sum_univ_eight]
theorem not_exists_weylReflection_alpha1_eq_hatAlpha2 :
    hatAlpha2 ∈ e8RootPlus ∧ ¬ ∃ (b : dp9Lattice) (hnorm : dp9Lattice.integralNorm b = -2),
      (weylReflection b hnorm).carrierEquiv (e8SimpleRoot 0) = hatAlpha2 := by
  refine ⟨hatAlpha2_mem_e8RootPlus, ?_⟩; rintro ⟨b, hnorm, heq⟩
  rw [weylReflection_carrierEquiv_apply] at heq
  set k := dp9Lattice.integralForm b (e8SimpleRoot 0)
  have hdiff : hatAlpha2 - e8SimpleRoot 0 = k • b := by rw [← heq]; abel
  have hn_lhs : dp9Lattice.integralNorm (hatAlpha2 - e8SimpleRoot 0) = -4 := by
    rw [e8SimpleRoot_zero]; simp [hatAlpha2, dp9Lattice_integralNorm_apply, Fin.sum_univ_eight]
  rw [hdiff, integralNorm_zsmul_eq, hnorm] at hn_lhs
  rcases (by omega : k ≤ -2 ∨ k = -1 ∨ k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h | h | h <;>
    nlinarith

private noncomputable def pairD8Root (i j : Fin 8) : dp9Lattice :=
  rulingFiber - matterCurve i - matterCurve j
private theorem pairD8Root_props {i j : Fin 8} (hij : i ≠ j) :
    pairD8Root i j ∈ d8Submodule ∧ pairD8Root i j ∉ a7Submodule ∧
      dp9Lattice.integralNorm (pairD8Root i j) = -2 :=
  ⟨by rw [mem_d8Submodule_iff]; simp [pairD8Root, map_sub, LinearMap.sub_apply],
    by rw [mem_a7Submodule_iff]; rintro ⟨_, _, hS⟩
       simp [pairD8Root, map_sub, LinearMap.sub_apply] at hS,
    by rw [integralNorm_apply]; simp [pairD8Root, map_sub, LinearMap.sub_apply, hij, hij.symm]⟩

/-- Subgroup generated by reflections along $(-2)$-roots in
$\Lambda_{D_8} \setminus \Lambda_{A_7}$. -/
noncomputable def d8NonA7WeylSubgroup : Subgroup (Isometry dp9Lattice dp9Lattice) :=
  Subgroup.closure { f | ∃ (b : dp9Lattice) (_ : b ∈ d8Submodule ∧ b ∉ a7Submodule)
    (hn : dp9Lattice.integralNorm b = -2), f = weylReflection b hn }
/-- Subgroup generated by reflections along $(-2)$-roots in
$(\Lambda_{D_8} \setminus \Lambda_{A_7}) \cap \Lambda_{E_8}$. -/
noncomputable def e8D8NonA7WeylSubgroup : Subgroup (Isometry dp9Lattice dp9Lattice) :=
  Subgroup.closure { f | ∃ (b : dp9Lattice)
    (_ : b ∈ d8Submodule ∧ b ∉ a7Submodule ∧ b ∈ e8Submodule)
    (hn : dp9Lattice.integralNorm b = -2), f = weylReflection b hn }
theorem e8D8NonA7WeylSubgroup_le_d8NonA7WeylSubgroup :
    e8D8NonA7WeylSubgroup ≤ d8NonA7WeylSubgroup :=
  Subgroup.closure_mono fun _ ⟨b, ⟨hbD, hbA, _⟩, hn, h⟩ ↦ ⟨b, ⟨hbD, hbA⟩, hn, h⟩
/-- Counterexample showing $\Lambda_{D_8} \setminus \Lambda_{A_7} \not\subset \Lambda_{E_8}$:
the $(-2)$-root $F - M_1 - M_2 \in \Lambda_{D_8} \setminus \Lambda_{A_7}$ pairs non-trivially
with $\sigma_0 = M_1$, so it lies outside $\Lambda_{E_8}$ and does not fix $\sigma_0$. -/
theorem d8NonA7_not_mem_e8Submodule_counterexample :
    let b := rulingFiber - matterCurve 0 - matterCurve 1
    b ∈ d8Submodule ∧ b ∉ a7Submodule ∧ dp9Lattice.integralNorm b = -2 ∧ b ∉ e8Submodule ∧
      ∀ hnorm : dp9Lattice.integralNorm b = -2,
        (weylReflection b hnorm).carrierEquiv zeroSection ≠ zeroSection := by
  intro b
  obtain ⟨hbD, hbA, hbn⟩ := pairD8Root_props (by decide : (0 : Fin 8) ≠ 1)
  refine ⟨hbD, hbA, hbn, ?_, fun hnorm hw ↦ ?_⟩
  · rw [mem_e8Submodule_iff, zeroSection_def]; simp [b, map_sub, LinearMap.sub_apply]
  · have hne : (weylReflection b hnorm).carrierEquiv zeroSection = zeroSection + b := by
      rw [weylReflection_carrierEquiv_apply]
      have hp : dp9Lattice.integralForm b zeroSection = 1 := by
        rw [zeroSection_def]; simp [b, map_sub, LinearMap.sub_apply]
      rw [hp, one_smul]
    rw [hne] at hw; have hb0 : b = 0 := add_eq_left.mp hw
    rw [hb0, integralNorm_zero] at hnorm; omega

private def pairOctet (i j : Fin 8) (hij : i ≠ j) : evenBitVectors :=
  ⟨fun k ↦ if k = i ∨ k = j then 1 else 0, by revert i j hij; decide⟩
private theorem pairOctet_apply (i j : Fin 8) (hij : i ≠ j) (k : Fin 8) :
    (pairOctet i j hij).1 k = if k = i ∨ k = j then 1 else 0 := rfl
private theorem pairOctet_add_apply (v : evenBitVectors) {i j : Fin 8} (hij : i ≠ j) (k : Fin 8) :
    (v + pairOctet i j hij).1 k = if k = i ∨ k = j then v.1 k + 1 else v.1 k := by
  change v.1 k + (pairOctet i j hij).1 k = _; rw [pairOctet_apply]; split_ifs <;> simp
private theorem pairD8Root_mem_e8Submodule {i j : Fin 8} (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
    pairD8Root i j ∈ e8Submodule := by
  rw [mem_e8Submodule_iff, zeroSection_def]
  simp [pairD8Root, map_sub, LinearMap.sub_apply, hi0, hj0]
private theorem weylReflection_pairD8Root_step (v : evenBitVectors) {i j : Fin 8}
    (hij : i ≠ j) (hi : v.1 i = 1) (hj : v.1 j = 1) :
    (weylReflection (pairD8Root i j) (pairD8Root_props hij).2.2).carrierEquiv
        (affineRootPlusOfVec (v + pairOctet i j hij)) = affineRootPlusOfVec v := by
  set v' := v + pairOctet i j hij
  have hv'i : v'.1 i = 0 := by rw [pairOctet_add_apply, hi]; simp [zmod2_one_add_one]
  have hv'j : v'.1 j = 0 := by rw [pairOctet_add_apply, hj]; simp [zmod2_one_add_one]
  have hv'k : ∀ k, k ≠ i → k ≠ j → v'.1 k = v.1 k := fun k hki hkj ↦ by
    rw [pairOctet_add_apply]; simp [hki, hkj]
  have hbv_rel : ∀ k : Fin 8, bitVal (v.1 k) =
      bitVal (v'.1 k) + (if k = i then 1 else 0) + (if k = j then 1 else 0) := fun k ↦ by
    by_cases hki : k = i
    · subst hki; simp [hi, hv'i, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki, hj, hv'j]
      · simp [hki, hkj, hv'k k hki hkj]
  have hhw : bitHalfWeight v' = bitHalfWeight v - 1 := by
    have h1 := two_mul_bitHalfWeight v; have h2 := two_mul_bitHalfWeight v'
    simp only [hbv_rel, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h1; omega
  have hform : dp9Lattice.integralForm (pairD8Root i j) (affineRootPlusOfVec v') = 1 := by
    rw [pairD8Root, affineRootPlusOfVec_eq]
    have hs0 : ∑ x : Fin 8, dp9Lattice.integralForm (rulingFiber - matterCurve i - matterCurve j)
        (bitVal (v'.1 x) • matterCurve x) = 0 := Finset.sum_eq_zero fun x _ ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [hv'i]
      · by_cases hxj : x = j
        · subst hxj; simp [hv'j]
        · simp [map_sub, LinearMap.sub_apply, Ne.symm hxi, Ne.symm hxj]
    rw [map_sub, map_add, map_zsmul, map_sum, hs0, sub_zero]; simp [map_sub, LinearMap.sub_apply]
  rw [weylReflection_carrierEquiv_apply, hform, one_smul, pairD8Root, affineRootPlusOfVec_eq v',
    affineRootPlusOfVec_eq v, hhw]
  have hsum : (∑ k : Fin 8, bitVal (v'.1 k) • matterCurve k) + matterCurve i + matterCurve j =
      ∑ k : Fin 8, bitVal (v.1 k) • matterCurve k := by
    have hs : ∀ a : Fin 8, matterCurve a = ∑ k : Fin 8, (if k = a then (1 : ℤ) else 0) •
        matterCurve k := fun a ↦ by simp
    rw [hs i, hs j, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, ← add_smul, ← hbv_rel k]
  rw [← hsum, sub_smul, one_smul]; abel
private theorem exists_two_ones_of_mem_evenBitVectors {v : evenBitVectors} (hv0 : v ≠ 0) :
    ∃ i j : Fin 8, i ≠ j ∧ v.1 i = 1 ∧ v.1 j = 1 := by
  have hex1 : ∃ i : Fin 8, v.1 i = 1 := by
    by_contra hall; push Not at hall; apply hv0; ext i
    exact (zmod2_eq_zero_or_one (v.1 i)).resolve_right (hall i)
  obtain ⟨i, hi⟩ := hex1; by_contra hno; push Not at hno
  have ho : ∀ j : Fin 8, j ≠ i → v.1 j = 0 := fun j hji ↦
    (zmod2_eq_zero_or_one (v.1 j)).resolve_right (hno i j hji.symm hi)
  have hsum := (mem_evenBitVectors_iff v.1).mp v.2
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ho j hji) (fun h ↦ absurd (Finset.mem_univ i) h),
    hi] at hsum; exact one_ne_zero hsum
private theorem orbit_aux :
    ∀ (m : ℕ) (v : evenBitVectors), (∑ k : Fin 8, (v.1 k).val) = m →
      (∃ g ∈ d8NonA7WeylSubgroup, g.carrierEquiv (e8SimpleRoot 0) = affineRootPlusOfVec v) ∧
        (v.1 0 = 0 → ∃ g ∈ e8D8NonA7WeylSubgroup,
          g.carrierEquiv (e8SimpleRoot 0) = affineRootPlusOfVec v) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro v hsum; by_cases hv0 : v = 0
    · subst hv0
      have h0_eq : (1 : Isometry dp9Lattice dp9Lattice).carrierEquiv
          (e8SimpleRoot 0) = affineRootPlusOfVec 0 := by
        rw [dp9Isom_one_carrierEquiv, e8SimpleRoot_zero, affineRootPlusOfVec_eq]
        have h := two_mul_bitHalfWeight 0
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, bitVal_zero, Finset.sum_const_zero] at h
        have hhw0 : bitHalfWeight 0 = 0 := by omega
        rw [hhw0]; simp; abel
      exact ⟨⟨1, d8NonA7WeylSubgroup.one_mem, h0_eq⟩,
        fun _ ↦ ⟨1, e8D8NonA7WeylSubgroup.one_mem, h0_eq⟩⟩
    · obtain ⟨i, j, hij, hi, hj⟩ := exists_two_ones_of_mem_evenBitVectors hv0
      set v' := v + pairOctet i j hij
      have hvi' : v'.1 i = 0 := by rw [pairOctet_add_apply, hi]; simp [zmod2_one_add_one]
      have hvj' : v'.1 j = 0 := by rw [pairOctet_add_apply, hj]; simp [zmod2_one_add_one]
      have hlt : ∑ k : Fin 8, (v'.1 k).val < m := by
        rw [← hsum]; refine Finset.sum_lt_sum (fun k _ ↦ ?_)
          ⟨i, Finset.mem_univ i, by rw [hvi', hi]; decide⟩
        by_cases hki : k = i
        · subst hki; rw [hvi']; exact Nat.zero_le _
        · by_cases hkj : k = j
          · subst hkj; rw [hvj']; exact Nat.zero_le _
          · have hvk : v'.1 k = v.1 k := by rw [pairOctet_add_apply]; simp [hki, hkj]
            rw [hvk]
      obtain ⟨⟨g1, hg1, hg1_eq⟩, he8⟩ := ih _ hlt v' rfl
      set w := weylReflection (pairD8Root i j) (pairD8Root_props hij).2.2
      have hw_mem : w ∈ d8NonA7WeylSubgroup := Subgroup.subset_closure
        ⟨pairD8Root i j, ⟨(pairD8Root_props hij).1, (pairD8Root_props hij).2.1⟩,
          (pairD8Root_props hij).2.2, rfl⟩
      refine ⟨⟨w * g1, d8NonA7WeylSubgroup.mul_mem hw_mem hg1, ?_⟩, fun hv00 ↦ ?_⟩
      · rw [dp9Isom_mul_carrierEquiv, hg1_eq]; exact weylReflection_pairD8Root_step v hij hi hj
      · have hi0 : i ≠ 0 := fun h ↦ by subst h; rw [hv00] at hi; exact zero_ne_one hi
        have hj0 : j ≠ 0 := fun h ↦ by subst h; rw [hv00] at hj; exact zero_ne_one hj
        have hv'0 : v'.1 0 = 0 := by rw [pairOctet_add_apply]; simp [hv00, hi0.symm, hj0.symm]
        obtain ⟨g2, hg2, hg2_eq⟩ := he8 hv'0
        have hw_e8 : w ∈ e8D8NonA7WeylSubgroup := Subgroup.subset_closure
          ⟨pairD8Root i j, ⟨(pairD8Root_props hij).1, (pairD8Root_props hij).2.1,
            pairD8Root_mem_e8Submodule hi0 hj0⟩, (pairD8Root_props hij).2.2, rfl⟩
        exact ⟨w * g2, e8D8NonA7WeylSubgroup.mul_mem hw_e8 hg2, by
          rw [dp9Isom_mul_carrierEquiv, hg2_eq]; exact weylReflection_pairD8Root_step v hij hi hj⟩
theorem exists_d8NonA7WeylSubgroup_map_alpha1_eq {r : dp9Lattice} (hr : r ∈ affineRootPlus) :
    ∃ g ∈ d8NonA7WeylSubgroup, g.carrierEquiv (e8SimpleRoot 0) = r := by
  obtain ⟨v, rfl⟩ := exists_evenBitVectors_of_mem_affineRootPlus hr; exact (orbit_aux _ v rfl).1
theorem exists_e8D8NonA7WeylSubgroup_map_alpha1_eq {r : dp9Lattice} (hr : r ∈ e8RootPlus) :
    ∃ g ∈ e8D8NonA7WeylSubgroup, g.carrierEquiv (e8SimpleRoot 0) = r := by
  obtain ⟨hE8, hn, hF⟩ := (mem_e8RootPlus_iff r).mp hr
  obtain ⟨v, rfl⟩ := exists_evenBitVectors_of_mem_affineRootPlus
    ((mem_affineRootPlus_iff r).mpr ⟨e8Submodule_le_affineE8Submodule hE8, hn, hF⟩)
  exact (orbit_aux _ v rfl).2 ((affineRootPlusOfVec_mem_e8RootPlus_iff v).mp hr)
theorem isometry_conj_fluxMonodromy {f : Isometry dp9Lattice dp9Lattice}
    (hfE : f.carrierEquiv ellipticFiber = ellipticFiber)
    (g : dp9Lattice) (hg : g ∈ affineE8Submodule) :
    f * fluxMonodromy g hg * f⁻¹ = fluxMonodromy (f.carrierEquiv g)
      (by rw [mem_affineE8Submodule_iff, ← hfE, f.carrierEquiv_map_integralForm]
          exact (mem_affineE8Submodule_iff g).mp hg) := by
  apply dp9Isom_ext; intro x
  simp only [dp9Isom_mul_carrierEquiv, dp9Isom_inv_carrierEquiv, fluxMonodromy_carrierEquiv_apply,
    map_sub, map_add, map_zsmul, hfE]
  have hfx : f.carrierEquiv (f.symm.carrierEquiv x) = x := by
    rw [Isometry.carrierEquiv_symm, LinearEquiv.apply_symm_apply]
  have hfnorm : dp9Lattice.integralNorm (f.carrierEquiv g) = dp9Lattice.integralNorm g := by
    rw [integralNorm_apply, f.carrierEquiv_map_integralForm, ← integralNorm_apply]
  rw [← f.carrierEquiv_map_integralForm g (f.symm.carrierEquiv x),
    ← f.carrierEquiv_map_integralForm ellipticFiber (f.symm.carrierEquiv x), hfE, hfx, hfnorm]
theorem weylReflection_conj_fluxMonodromy {b : dp9Lattice} (hb : b ∈ affineE8Submodule)
    (hnorm : dp9Lattice.integralNorm b = -2) (g : dp9Lattice) (hg : g ∈ affineE8Submodule) :
    weylReflection b hnorm * fluxMonodromy g hg * weylReflection b hnorm =
      fluxMonodromy ((weylReflection b hnorm).carrierEquiv g)
        (by rw [mem_affineE8Submodule_iff, weylReflection_carrierEquiv_apply]
            simp [(mem_affineE8Submodule_iff b).mp hb,
              (mem_affineE8Submodule_iff g).mp hg]) := by
  have hbE : (weylReflection b hnorm).carrierEquiv ellipticFiber = ellipticFiber := by
    rw [weylReflection_carrierEquiv_apply, (mem_affineE8Submodule_iff b).mp hb, zero_smul,
      add_zero]
  simpa [inv_eq_of_mul_eq_one_right (weylReflection_mul_self b hnorm)] using
    isometry_conj_fluxMonodromy hbE g hg

/-! ### 2. Section 5.6 & Section 6: Theorem 5.1 and Infinite Order of Non-Zero Monodromies -/

@[simp] theorem fluxMonodromy_zero : fluxMonodromy 0 affineE8Submodule.zero_mem = 1 := by
  rw [fluxMonodromy_eq_eichlerTransvection]
  have hz : (⟨-(0 : dp9Lattice), mem_evenOrthogonal_ellipticFiber_of_mem_affineE8
      (affineE8Submodule.neg_mem affineE8Submodule.zero_mem)⟩ :
      dp9Lattice.evenOrthogonal ellipticFiber) = 0 := by ext1; simp
  rw [hz, eichlerTransvection_zero]
theorem fluxMonodromy_add (g g' : dp9Lattice) (hg : g ∈ affineE8Submodule)
    (hg' : g' ∈ affineE8Submodule) :
    fluxMonodromy (g + g') (affineE8Submodule.add_mem hg hg') =
      fluxMonodromy g hg * fluxMonodromy g' hg' := by
  rw [fluxMonodromy_eq_eichlerTransvection, fluxMonodromy_eq_eichlerTransvection,
    fluxMonodromy_eq_eichlerTransvection, ← eichlerTransvection_add]
  congr 1; ext1; simp [neg_add_rev, add_comm]
theorem fluxMonodromy_neg (g : dp9Lattice) (hg : g ∈ affineE8Submodule) :
    fluxMonodromy (-g) (affineE8Submodule.neg_mem hg) = (fluxMonodromy g hg)⁻¹ := by
  rw [fluxMonodromy_eq_eichlerTransvection, fluxMonodromy_eq_eichlerTransvection,
    ← eichlerTransvection_neg]; congr 1
theorem fluxMonodromy_zsmul (k : ℤ) (g : dp9Lattice) (hg : g ∈ affineE8Submodule) :
    fluxMonodromy (k • g) (affineE8Submodule.smul_mem k hg) = fluxMonodromy g hg ^ k := by
  rw [fluxMonodromy_eq_eichlerTransvection, fluxMonodromy_eq_eichlerTransvection,
    ← eichlerTransvection_zsmul]; congr 1; ext1; simp [smul_neg]
theorem fluxMonodromy_general_formula (g : dp9Lattice) (hg : g ∈ affineE8Submodule)
    (x : Fin 10 → ℚ) :
    let F : Fin 10 → ℚ := 2 • (g : Fin 10 → ℚ)
    let E : Fin 10 → ℚ := ellipticFiber
    fluxMonodromy g hg x = x + (dp9Lattice.form F x / 2) • E - (dp9Lattice.form E x / 2) • F -
      (dp9Lattice.form F F / 8 * dp9Lattice.form E x) • E := by
  intro F E; rw [fluxMonodromy_eq_eichlerTransvection, eichlerTransvection_apply]
  have hFg : F = (2 : ℚ) • (g : Fin 10 → ℚ) := by simp [F, two_smul]
  have hgx : dp9Lattice.form x ((-g : dp9Lattice) : Fin 10 → ℚ) =
      -dp9Lattice.form (g : Fin 10 → ℚ) x := by
    rw [Submodule.coe_neg, LinearMap.map_neg, dp9_form_symm]
  rw [hFg, dp9_form_symm x (ellipticFiber : Fin 10 → ℚ), hgx]
  simp only [Submodule.coe_neg, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    smul_eq_mul]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, E]; ring

/-- The even non-center geometric flux lattice $2\Lambda_{E_8} \subset I_{1,9}$. -/
noncomputable def evenE8FluxSubmodule : Submodule ℤ dp9Lattice :=
  e8Submodule.map (LinearMap.lsmul ℤ dp9Lattice (2 : ℤ))
theorem mem_evenE8FluxSubmodule_iff (F : dp9Lattice) :
    F ∈ evenE8FluxSubmodule ↔ ∃ g ∈ e8Submodule, (2 : ℤ) • g = F := by
  rw [evenE8FluxSubmodule, Submodule.mem_map]
  exact ⟨fun ⟨g, hg, h⟩ ↦ ⟨g, hg, h⟩, fun ⟨g, hg, h⟩ ↦ ⟨g, hg, h⟩⟩
private theorem two_zsmul_injective {x y : dp9Lattice} (h : (2 : ℤ) • x = (2 : ℤ) • y) :
    x = y := by
  apply dp9Coord.injective; ext j; have hj := congr_fun (congrArg dp9Coord h) j
  simp only [map_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_id] at hj; linarith
/-- Linear equivalence $\mathcal{F} \mapsto \mathcal{F}/2$ from $2\Lambda_{E_8}$ to
$\Lambda_{E_8}$. -/
noncomputable def evenE8FluxHalfEquiv : evenE8FluxSubmodule ≃ₗ[ℤ] e8Submodule :=
  ((LinearEquiv.ofInjective (e8Submodule.subtype.comp (LinearMap.lsmul ℤ e8Submodule (2 : ℤ)))
    (fun _ _ hxy ↦ Subtype.ext (two_zsmul_injective (by simpa using hxy)))).trans
    (LinearEquiv.ofEq _ _ (by
      ext x; exact ⟨fun ⟨g, hg⟩ ↦ (mem_evenE8FluxSubmodule_iff _).mpr ⟨g.1, g.2, hg⟩,
        fun hx ↦ let ⟨g, hg, h⟩ := (mem_evenE8FluxSubmodule_iff x).mp hx; ⟨⟨g, hg⟩, h⟩⟩))).symm
@[simp] theorem two_smul_evenE8FluxHalfEquiv (F : evenE8FluxSubmodule) :
    (2 : ℤ) • (evenE8FluxHalfEquiv F : dp9Lattice) = (F : dp9Lattice) := by
  obtain ⟨g, hg, hgF⟩ := (mem_evenE8FluxSubmodule_iff F.1).mp F.2
  have heq : evenE8FluxHalfEquiv F = ⟨g, hg⟩ := evenE8FluxHalfEquiv.symm.injective
    (by rw [LinearEquiv.symm_apply_apply]; ext1; exact hgF.symm)
  rw [heq]; exact hgF
/-- Group homomorphism $\gamma \mapsto \mathcal{M}[2\gamma]$ on $\Lambda_{E_8}$. -/
noncomputable def fluxMonodromyHom :
    e8Submodule →+ Additive (Isometry dp9Lattice dp9Lattice) where
  toFun g := Additive.ofMul (fluxMonodromy g.1 (e8Submodule_le_affineE8Submodule g.2))
  map_zero' := by change Additive.ofMul (fluxMonodromy 0 _) = 0; rw [fluxMonodromy_zero]; rfl
  map_add' g g' := by
    change Additive.ofMul (fluxMonodromy (g.1 + g'.1) _) =
      Additive.ofMul (fluxMonodromy g.1 _) + Additive.ofMul (fluxMonodromy g'.1 _)
    rw [fluxMonodromy_add]; rfl
/-- Group homomorphism $\mathcal{M} : 2\Lambda_{E_8} \to \mathrm{Isometry}(I_{1,9}, I_{1,9})$. -/
noncomputable def evenFluxMonodromyHom :
    evenE8FluxSubmodule →+ Additive (Isometry dp9Lattice dp9Lattice) :=
  fluxMonodromyHom.comp evenE8FluxHalfEquiv.toAddMonoidHom
@[simp] theorem toMul_evenFluxMonodromyHom_two_smul (g : dp9Lattice) (hg : g ∈ e8Submodule) :
    Additive.toMul (evenFluxMonodromyHom
      ⟨(2 : ℤ) • g, (mem_evenE8FluxSubmodule_iff _).mpr ⟨g, hg, rfl⟩⟩) =
      fluxMonodromy g (e8Submodule_le_affineE8Submodule hg) := by
  set F : evenE8FluxSubmodule := ⟨(2 : ℤ) • g, (mem_evenE8FluxSubmodule_iff _).mpr ⟨g, hg, rfl⟩⟩
  change fluxMonodromy (evenE8FluxHalfEquiv F : dp9Lattice) _ = _
  have hh := two_zsmul_injective (two_smul_evenE8FluxHalfEquiv F); congr 1
/-- Subgroup of $\mathrm{Aut}(I_{1,9})$ generated by $\mathcal{M}[2\alpha_1] = (\mu_s \mu_{t,4})^2$
and Weyl reflections along $(-2)$-roots in $(\Lambda_{D_8} \setminus \Lambda_{A_7}) \cap
\Lambda_{E_8}$ (matching §4.2–4.3 and §5.5). -/
noncomputable def geometricFluxAutomorphismSubgroup : Subgroup (Isometry dp9Lattice dp9Lattice) :=
  Subgroup.closure (insert (wallComp muS (muTN 4) ^ 2)
    { f | ∃ (b : dp9Lattice) (_ : b ∈ d8Submodule ∧ b ∉ a7Submodule ∧ b ∈ e8Submodule)
        (hn : dp9Lattice.integralNorm b = -2), f = weylReflection b hn })

private theorem e8D8NonA7WeylSubgroup_le_geometric :
    e8D8NonA7WeylSubgroup ≤ geometricFluxAutomorphismSubgroup :=
  Subgroup.closure_mono (Set.subset_insert _ _)
private theorem d8NonA7WeylSubgroup_fixes_ellipticFiber {w : Isometry dp9Lattice dp9Lattice}
    (hw : w ∈ d8NonA7WeylSubgroup) : w.carrierEquiv ellipticFiber = ellipticFiber := by
  induction hw using Subgroup.closure_induction with
  | mem f hf =>
    obtain ⟨b, ⟨hbD, _⟩, hn, rfl⟩ := hf; exact (weylReflection_d8_fixes_fibers hbD hn).2
  | one => simp
  | mul _ _ _ _ hf hg => simp [hf, hg]
  | inv f _ hf =>
    rw [dp9Isom_inv_carrierEquiv]; apply f.carrierEquiv.injective
    rw [Isometry.carrierEquiv_symm, LinearEquiv.apply_symm_apply, hf]
private theorem neg_mem_e8RootSet {r : dp9Lattice} (hr : r ∈ e8RootPlus ∪ e8RootMinus) :
    -r ∈ e8RootPlus ∪ e8RootMinus := by
  rcases hr with hr | hr
  · obtain ⟨h1, h2, h3⟩ := (mem_e8RootPlus_iff r).mp hr
    exact Or.inr ((mem_e8RootMinus_iff (-r)).mpr
      ⟨e8Submodule.neg_mem h1, by rw [integralNorm_neg, h2], by simp [h3]⟩)
  · obtain ⟨h1, h2, h3⟩ := (mem_e8RootMinus_iff r).mp hr
    exact Or.inl ((mem_e8RootPlus_iff (-r)).mpr
      ⟨e8Submodule.neg_mem h1, by rw [integralNorm_neg, h2], by simp [h3]⟩)
theorem e8RootSet_mem_affineE8 {r : dp9Lattice} (hr : r ∈ e8RootPlus ∪ e8RootMinus) :
    r ∈ affineE8Submodule :=
  hr.elim (fun h ↦ e8Submodule_le_affineE8Submodule ((mem_e8RootPlus_iff r).mp h).1)
    (fun h ↦ e8Submodule_le_affineE8Submodule ((mem_e8RootMinus_iff r).mp h).1)
private theorem rootList_neg_sum (ly : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus }) :
    ((ly.map fun r ↦ (⟨-r.1, neg_mem_e8RootSet r.2⟩ :
        { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus })).map Subtype.val).sum =
      -(ly.map Subtype.val).sum := by
  induction ly with
  | nil => simp
  | cons _ _ ihl => simp only [List.map_cons, List.sum_cons]; rw [ihl]; abel
theorem exists_e8RootList_fluxMonodromy_prod {g : dp9Lattice} (hg : g ∈ e8Submodule) :
    ∃ rs : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus },
      (rs.map Subtype.val).sum = g ∧ fluxMonodromy g (e8Submodule_le_affineE8Submodule hg) =
        (rs.map fun r ↦ fluxMonodromy r.1 (e8RootSet_mem_affineE8 r.2)).prod := by
  have hlist : ∃ rs : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus },
      (rs.map Subtype.val).sum = g := by
    rw [← span_e8RootSet_eq_e8Submodule] at hg
    induction hg using Submodule.span_induction with
    | mem r hr => exact ⟨[⟨r, hr⟩], by simp⟩
    | zero => exact ⟨[], by simp⟩
    | add _ _ _ _ hy hz =>
      obtain ⟨ly, rfl⟩ := hy; obtain ⟨lz, rfl⟩ := hz; exact ⟨ly ++ lz, by simp⟩
    | smul k _ _ hy =>
      obtain ⟨ly, rfl⟩ := hy
      let lyNeg : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus } :=
        ly.map fun r ↦ ⟨-r.1, neg_mem_e8RootSet r.2⟩
      have hneg := rootList_neg_sum ly
      induction k using Int.induction_on with
      | zero => exact ⟨[], by simp⟩
      | succ m ihm =>
        obtain ⟨lm, hlm⟩ := ihm; exact ⟨lm ++ ly, by simp [hlm, add_smul, one_smul]⟩
      | pred m ihm => obtain ⟨lm, hlm⟩ := ihm; exact ⟨lm ++ lyNeg, by
          rw [List.map_append, List.sum_append, hlm]; dsimp only [lyNeg]; rw [hneg]; module⟩
  obtain ⟨rs, rfl⟩ := hlist; refine ⟨rs, rfl, ?_⟩
  have hmem : ∀ ls : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus },
      (ls.map Subtype.val).sum ∈ affineE8Submodule := fun ls ↦ by
    induction ls with
    | nil => simp
    | cons r _ iht => exact affineE8Submodule.add_mem (e8RootSet_mem_affineE8 r.2) iht
  have hprod : ∀ (ls : List { r : dp9Lattice // r ∈ e8RootPlus ∪ e8RootMinus })
      (hls : (ls.map Subtype.val).sum ∈ affineE8Submodule),
      fluxMonodromy (ls.map Subtype.val).sum hls =
        (ls.map fun r ↦ fluxMonodromy r.1 (e8RootSet_mem_affineE8 r.2)).prod := fun ls ↦ by
    induction ls with
    | nil => intro _; simp
    | cons r t iht =>
      intro _; simp only [List.map_cons, List.sum_cons, List.prod_cons]
      rw [fluxMonodromy_add r.1 _ (e8RootSet_mem_affineE8 r.2) (hmem t), iht (hmem t)]
  exact hprod rs _
private theorem fluxMonodromy_e8RootPlus_mem_geometric {r : dp9Lattice} (hr : r ∈ e8RootPlus) :
    fluxMonodromy r (e8Submodule_le_affineE8Submodule ((mem_e8RootPlus_iff r).mp hr).1) ∈
      geometricFluxAutomorphismSubgroup := by
  have ha1 : e8SimpleRoot 0 ∈ affineRootPlus := by
    rw [mem_affineRootPlus_iff, e8SimpleRoot_zero]
    exact ⟨by rw [mem_affineE8Submodule_iff]; simp [map_sub, LinearMap.sub_apply],
      by simp [dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      by simp [map_sub, LinearMap.sub_apply]⟩
  have hM0 : fluxMonodromy (e8SimpleRoot 0) (mem_affineE8_of_mem_affineRootPlus ha1) ∈
      geometricFluxAutomorphismSubgroup := by
    have hsq := wallComp_weylReflection_muTN_four_sq ha1
    rw [weylReflection_e8SimpleRoot_zero_eq_muS] at hsq; rw [← hsq]
    exact Subgroup.subset_closure (Set.mem_insert _ _)
  obtain ⟨h1, _, _⟩ := (mem_e8RootPlus_iff r).mp hr
  obtain ⟨w, hw, hw_eq⟩ := exists_e8D8NonA7WeylSubgroup_map_alpha1_eq hr
  have hconj := isometry_conj_fluxMonodromy
    (d8NonA7WeylSubgroup_fixes_ellipticFiber (e8D8NonA7WeylSubgroup_le_d8NonA7WeylSubgroup hw))
    (e8SimpleRoot 0) (mem_affineE8_of_mem_affineRootPlus ha1)
  have heq_m : fluxMonodromy r (e8Submodule_le_affineE8Submodule h1) =
      w * fluxMonodromy (e8SimpleRoot 0) (mem_affineE8_of_mem_affineRootPlus ha1) * w⁻¹ := by
    rw [hconj]; congr 1; exact hw_eq.symm
  rw [heq_m]; exact geometricFluxAutomorphismSubgroup.mul_mem
    (geometricFluxAutomorphismSubgroup.mul_mem (e8D8NonA7WeylSubgroup_le_geometric hw) hM0)
    (geometricFluxAutomorphismSubgroup.inv_mem (e8D8NonA7WeylSubgroup_le_geometric hw))
theorem fluxMonodromy_mem_geometricFluxAutomorphismSubgroup {g : dp9Lattice}
    (hg : g ∈ e8Submodule) :
    fluxMonodromy g (e8Submodule_le_affineE8Submodule hg) ∈
      geometricFluxAutomorphismSubgroup := by
  obtain ⟨rs, _, hprod⟩ := exists_e8RootList_fluxMonodromy_prod hg
  rw [hprod]; refine geometricFluxAutomorphismSubgroup.list_prod_mem fun f hf ↦ ?_
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hf
  rcases r.2 with hr | hr
  · exact fluxMonodromy_e8RootPlus_mem_geometric hr
  · obtain ⟨h1, h2, h3⟩ := (mem_e8RootMinus_iff r.1).mp hr
    have hmr : -r.1 ∈ e8RootPlus := (mem_e8RootPlus_iff (-r.1)).mpr
      ⟨e8Submodule.neg_mem h1, by rw [integralNorm_neg, h2], by simp [h3]⟩
    have hinv : fluxMonodromy r.1 (e8RootSet_mem_affineE8 r.2) =
        (fluxMonodromy (-r.1) (e8Submodule_le_affineE8Submodule (e8Submodule.neg_mem h1)))⁻¹ := by
      simpa using fluxMonodromy_neg (-r.1)
        (e8Submodule_le_affineE8Submodule (e8Submodule.neg_mem h1))
    rw [hinv]; exact geometricFluxAutomorphismSubgroup.inv_mem
      (fluxMonodromy_e8RootPlus_mem_geometric hmr)
theorem fluxMonodromy_carrierEquiv_of_mem_affineE8 (g : dp9Lattice) (hg : g ∈ affineE8Submodule)
    {d : dp9Lattice} (hd : d ∈ affineE8Submodule) :
    (fluxMonodromy g hg).carrierEquiv d = d + dp9Lattice.integralForm g d • ellipticFiber := by
  have hEd : dp9Lattice.integralForm ellipticFiber d = 0 := by
    rw [dp9Lattice.isSymm_integralForm.eq, (mem_affineE8Submodule_iff d).mp hd]
  rw [fluxMonodromy_carrierEquiv_apply, hEd]; simp
private theorem zsmul_ellipticFiber_eq_zero_iff (k : ℤ) : k • ellipticFiber = 0 ↔ k = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  have h0 := congr_fun (congrArg dp9Coord h) 0
  simp only [map_zsmul, dp9Coord_ellipticFiber, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte,
    Pi.smul_apply, zsmul_eq_mul, Int.cast_id, map_zero, Pi.zero_apply] at h0; omega
theorem fluxMonodromy_fixes_iff_ortho (g : dp9Lattice) (hg : g ∈ affineE8Submodule)
    {d : dp9Lattice} (hd : d ∈ e8Submodule) :
    (fluxMonodromy g hg).carrierEquiv d = d ↔ dp9Lattice.integralForm (2 • g) d = 0 := by
  rw [fluxMonodromy_carrierEquiv_of_mem_affineE8 g hg (e8Submodule_le_affineE8Submodule hd)]
  have hc : d + dp9Lattice.integralForm g d • ellipticFiber = d ↔
      dp9Lattice.integralForm g d • ellipticFiber = 0 :=
    ⟨fun h ↦ by simpa [add_sub_cancel_left] using congrArg (· - d) h, fun h ↦ by rw [h, add_zero]⟩
  rw [hc, zsmul_ellipticFiber_eq_zero_iff, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul,
    Nat.cast_ofNat]; omega
theorem existsUnique_evenE8Flux_weightMap {f : Fin 8 → ℚ}
    (hf : ∃ w ∈ fieldTheoryE8Lattice, (2 : ℤ) • w = f) :
    ∃! F : dp9Lattice, F ∈ evenE8FluxSubmodule ∧ weightMap F = f := by
  obtain ⟨w, hw, rfl⟩ := hf; have hw' : w ∈ (fieldTheoryE8Lattice : Set (Fin 8 → ℚ)) := hw
  rw [← weightMap_image_e8Submodule] at hw'; obtain ⟨g, hg, rfl⟩ := hw'
  refine ⟨(2 : ℤ) • g, ⟨(mem_evenE8FluxSubmodule_iff _).mpr ⟨g, hg, rfl⟩,
    map_zsmul weightMap 2 g⟩, ?_⟩
  rintro F ⟨hFmem, hF⟩; obtain ⟨g', hg', rfl⟩ := (mem_evenE8FluxSubmodule_iff F).mp hFmem
  rw [map_zsmul] at hF
  have hwg : weightMap g' = weightMap g := by
    ext i; have hi := congr_fun hF i; simp only [Pi.smul_apply, zsmul_eq_mul] at hi
    push_cast at hi; linarith
  rw [weightMap_injOn_e8Submodule hg' hg hwg]
theorem fluxMonodromy_ne_one_and_not_isOfFinOrder {g : dp9Lattice} (hg : g ∈ e8Submodule)
    (hg0 : g ≠ 0) :
    fluxMonodromy g (e8Submodule_le_affineE8Submodule hg) ≠ 1 ∧
      ¬ IsOfFinOrder (fluxMonodromy g (e8Submodule_le_affineE8Submodule hg)) := by
  have hu0 : dp9Lattice.form (ellipticFiber : Fin 10 → ℚ) ≠ 0 := fun h0 ↦ by
    have hz : dp9Lattice.form (ellipticFiber : Fin 10 → ℚ) (zeroSection : Fin 10 → ℚ) = 0 := by
      rw [h0]; rfl
    rw [← integralForm_cast, integralForm_ellipticFiber_zeroSection] at hz; norm_num at hz
  have hnot_span : ((-g : dp9Lattice) : Fin 10 → ℚ) ∉ ℚ ∙ (ellipticFiber : Fin 10 → ℚ) := by
    rw [Submodule.mem_span_singleton]; rintro ⟨q, hq⟩
    have hp := congrArg (fun v ↦ dp9Lattice.form v (zeroSection : Fin 10 → ℚ)) hq
    simp only [map_smul, Submodule.coe_neg, map_neg, LinearMap.smul_apply, LinearMap.neg_apply,
      smul_eq_mul] at hp
    rw [← integralForm_cast, integralForm_ellipticFiber_zeroSection,
      ← integralForm_cast, ((mem_e8Submodule_iff g).mp hg).2] at hp
    norm_num at hp; rw [hp, zero_smul] at hq; exact hg0 (Subtype.ext (neg_eq_zero.mp hq.symm))
  have hinf : ¬ IsOfFinOrder (fluxMonodromy g (e8Submodule_le_affineE8Submodule hg)) := by
    rw [fluxMonodromy_eq_eichlerTransvection]
    exact not_isOfFinOrder_eichlerTransvection integralNorm_ellipticFiber hu0 hnot_span
  exact ⟨fun h1 ↦ hinf (h1 ▸ IsOfFinOrder.one), hinf⟩
theorem evenFluxMonodromyHom_injective : Function.Injective evenFluxMonodromyHom := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro F hF; rw [AddMonoidHom.mem_ker] at hF; by_contra hF0
  have hg0 : (evenE8FluxHalfEquiv F : dp9Lattice) ≠ 0 := fun h0 ↦ hF0 (Subtype.ext
      (by rw [Submodule.coe_zero, ← two_smul_evenE8FluxHalfEquiv F, h0, smul_zero]))
  exact (fluxMonodromy_ne_one_and_not_isOfFinOrder (evenE8FluxHalfEquiv F).2 hg0).1
    (congrArg Additive.toMul hF)
/-- Theorem 5.1 (§5.6): Eichler–Siegel action eq. (5.40), membership in
`geometricFluxAutomorphismSubgroup` (the induced $I_{1,9}$ subgroup of $\mathrm{Aut}(X_S^f)$),
invariant flavor sublattice eq. (5.47), and injective homomorphism eq. (5.41). -/
theorem theorem_5_1_flux_monodromy (F : evenE8FluxSubmodule) :
    let M := Additive.toMul (evenFluxMonodromyHom F)
    (∀ x : Fin 10 → ℚ,
      M x = x + (dp9Lattice.form (F.1 : Fin 10 → ℚ) x / 2) • (ellipticFiber : Fin 10 → ℚ) -
          (dp9Lattice.form (ellipticFiber : Fin 10 → ℚ) x / 2) • (F.1 : Fin 10 → ℚ) -
          (dp9Lattice.form (F.1 : Fin 10 → ℚ) (F.1 : Fin 10 → ℚ) / 8 *
            dp9Lattice.form (ellipticFiber : Fin 10 → ℚ) x) • (ellipticFiber : Fin 10 → ℚ)) ∧
      M ∈ geometricFluxAutomorphismSubgroup ∧
      (∀ d ∈ e8Submodule, M.carrierEquiv d = d ↔ dp9Lattice.integralForm F.1 d = 0) ∧
      Function.Injective evenFluxMonodromyHom := by
  intro M; set g := evenE8FluxHalfEquiv F
  have hM : M = fluxMonodromy g.1 (e8Submodule_le_affineE8Submodule g.2) := rfl
  have h2n : (2 : ℕ) • (g : dp9Lattice) = F.1 := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, Nat.cast_ofNat]; exact two_smul_evenE8FluxHalfEquiv F
  have hF2 : (F.1 : Fin 10 → ℚ) = 2 • ((g : dp9Lattice) : Fin 10 → ℚ) := by rw [← h2n]; rfl
  refine ⟨fun x ↦ ?_, hM ▸ fluxMonodromy_mem_geometricFluxAutomorphismSubgroup g.2,
    fun d hd ↦ ?_, evenFluxMonodromyHom_injective⟩
  · rw [hM, hF2]; exact fluxMonodromy_general_formula g.1 (e8Submodule_le_affineE8Submodule g.2) x
  · rw [hM, ← h2n]
    exact fluxMonodromy_fixes_iff_ortho g.1 (e8Submodule_le_affineE8Submodule g.2) hd

/-! ### 3. Sections 5.3, 5.4, 5.7: Examples $n = 4, 3, 2, 1$ and Flavor Lattice Isometries -/

/-- Positive $E_8$ root $\hat{\alpha}_3 = \Sigma - M_7 - M_8$. -/
noncomputable def hatAlpha3 : dp9Lattice := rulingSection - matterCurve 6 - matterCurve 7
/-- Positive $E_8$ root $\hat{\alpha}_1 = \Sigma + 2F - \sum_{i=3}^8 M_i$. -/
noncomputable def hatAlpha1 : dp9Lattice :=
  rulingSection + 2 • rulingFiber - (matterCurve 2 + matterCurve 3 + matterCurve 4 +
    matterCurve 5 + matterCurve 6 + matterCurve 7)
/-- Unified positive root $\hat{\alpha}_n = \alpha_+((0^{2n}, 1^{8-2n}))$ for $n \in \{0..4\}$. -/
noncomputable def hatAlpha (n : Fin 5) : dp9Lattice := affineRootPlusOfVec (complementOctet n)
theorem hatAlpha_def (n : Fin 5) : hatAlpha n = affineRootPlusOfVec (complementOctet n) := by rfl
/-- Half-flux $\frac{1}{2}\mathcal{F}_n = \alpha_1 + \hat{\alpha}_n$. -/
noncomputable def halfFlux (n : Fin 5) : dp9Lattice := e8SimpleRoot 0 + hatAlpha n
/-- Even geometric flux $\mathcal{F}_n = 2\alpha_1 + 2\hat{\alpha}_n$. -/
noncomputable def exampleFlux (n : Fin 5) : dp9Lattice := (2 : ℤ) • halfFlux n

theorem hatAlpha_eq_cases :
    hatAlpha 4 = e8SimpleRoot 0 ∧ hatAlpha 3 = hatAlpha3 ∧
      hatAlpha 2 = hatAlpha2 ∧ hatAlpha 1 = hatAlpha1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply dp9Coord.injective; ext j; fin_cases j <;>
    simp [hatAlpha, affineRootPlusOfVec_eq, e8SimpleRoot_zero, hatAlpha3, hatAlpha2,
      hatAlpha1, Fin.sum_univ_eight])
theorem hatAlpha_mem_affineRootPlus (n : Fin 5) : hatAlpha n ∈ affineRootPlus :=
  affineRootPlusOfVec_mem (complementOctet n)
theorem hatAlpha_mem_e8RootPlus {n : Fin 5} (hn0 : n ≠ 0) : hatAlpha n ∈ e8RootPlus := by
  rw [hatAlpha, affineRootPlusOfVec_mem_e8RootPlus_iff]; fin_cases n <;> simp_all
theorem halfFlux_mem_affineE8 (n : Fin 5) : halfFlux n ∈ affineE8Submodule :=
  affineE8Submodule.add_mem (e8Submodule_le_affineE8Submodule (e8SimpleRoot_mem 0))
    (mem_affineE8_of_mem_affineRootPlus (hatAlpha_mem_affineRootPlus n))
theorem halfFlux_mem_e8Submodule {n : Fin 5} (hn0 : n ≠ 0) : halfFlux n ∈ e8Submodule :=
  e8Submodule.add_mem (e8SimpleRoot_mem 0)
    ((mem_e8RootPlus_iff _).mp (hatAlpha_mem_e8RootPlus hn0)).1
theorem exampleFlux_mem_evenE8FluxSubmodule {n : Fin 5} (hn0 : n ≠ 0) :
    exampleFlux n ∈ evenE8FluxSubmodule :=
  (mem_evenE8FluxSubmodule_iff _).mpr ⟨halfFlux n, halfFlux_mem_e8Submodule hn0, rfl⟩
theorem weightMap_halfFlux_and_exampleFlux (n : Fin 5) (i : Fin 8) :
    weightMap (halfFlux n) i = (if i.val < 2 * n.val then -1 else 0) ∧
      weightMap (exampleFlux n) i = (if i.val < 2 * n.val then -2 else 0) := by
  have hh : weightMap (halfFlux n) i = if i.val < 2 * n.val then -1 else 0 := by
    rw [halfFlux, hatAlpha, affineRootPlusOfVec_eq, map_add, weightMap_e8SimpleRoot_zero,
      map_sub, map_add, map_zsmul, map_sum, weightMap_rulingSection, weightMap_rulingFiber]
    fin_cases n <;> fin_cases i <;>
      (simp [basicFluxTubeWeight_apply, Fin.sum_univ_eight]; norm_num)
  refine ⟨hh, ?_⟩
  rw [exampleFlux, map_zsmul, Pi.smul_apply, hh, zsmul_eq_mul]; split_ifs <;> norm_num
theorem halfFlux_integralForm_eq_sum_weightMap (n : Fin 5) {g : dp9Lattice}
    (hg : g ∈ affineE8Submodule) :
    (dp9Lattice.integralForm (halfFlux n) g : ℚ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), weightMap g i := by
  have hdot := weightMap_dot_of_mem_affineE8 (halfFlux_mem_affineE8 n) hg
  have hw : ∀ i : Fin 8, weightMap (halfFlux n) i * weightMap g i =
      if i.val < 2 * n.val then -weightMap g i else 0 := fun i ↦ by
    rw [(weightMap_halfFlux_and_exampleFlux n i).1]; split_ifs <;> ring
  simp only [hw, Finset.sum_ite, Finset.sum_neg_distrib, Finset.sum_const_zero, add_zero] at hdot
  linarith
private theorem halfFlux_pair_e8SimpleRoot (n : Fin 5) (k : Fin 8) :
    dp9Lattice.integralForm (halfFlux n) (e8SimpleRoot k) =
      match n.val, k.val with
      | 4, 0 => -4 | 4, 2 => 2 | 3, 0 => -3 | 3, 3 => 1
      | 2, 0 => -2 | 2, 5 => 1 | 1, 0 => -1 | 1, 7 => 1 | _, _ => 0 := by
  apply Int.cast_injective (α := ℚ)
  rw [halfFlux_integralForm_eq_sum_weightMap n
    (e8Submodule_le_affineE8Submodule (e8SimpleRoot_mem k)), Finset.sum_filter]
  fin_cases k <;> rw [e8SimpleRoot_apply, affineE8SimpleRoot_def] <;>
    (fin_cases n <;>
      simp [Fin.sum_univ_eight, basicFluxTubeWeight_apply, Pi.single_apply] <;> norm_num)
theorem muTN_four_conj_muTN_muS (n : Fin 5) :
    muTN 4 * muTN n * muS * muTN n * muTN 4 =
      weylReflection (hatAlpha n)
        (integralNorm_of_mem_affineRootPlus (hatAlpha_mem_affineRootPlus n)) := by
  rw [muTN_eq_muTVec_prefixOctet 4, muTN_eq_muTVec_prefixOctet n, muTVec_mul]
  have h2 : muTVec (prefixOctet n) * muTVec (prefixOctet 4) = muTVec (complementOctet n) := by
    rw [muTVec_mul, add_comm]; rfl
  have heq := (weylReflection_eq_muTVec_muS_muTVec (complementOctet n)).1.symm
  calc
    muTVec (complementOctet n) * muS * muTVec (prefixOctet n) * muTVec (prefixOctet 4) =
        muTVec (complementOctet n) * muS * muTVec (complementOctet n) := by rw [mul_assoc, h2]
    _ = _ := by rw [heq]; apply dp9Isom_ext; intro x; simp [hatAlpha_def]
theorem wallStack_example_monodromy_sq (n : Fin 5) :
    wallStack [muS, muTN 4, muS, muTN n] ^ 2 =
      fluxMonodromy (halfFlux n) (halfFlux_mem_affineE8 n) := by
  have ha1 : e8SimpleRoot 0 ∈ affineRootPlus := by
    rw [mem_affineRootPlus_iff, e8SimpleRoot_zero]
    exact ⟨by rw [mem_affineE8Submodule_iff]; simp [map_sub, LinearMap.sub_apply],
      by simp [dp9Lattice_integralNorm_apply, Fin.sum_univ_eight],
      by simp [map_sub, LinearMap.sub_apply]⟩
  have hm0 := wallComp_weylReflection_muTN_four_sq ha1
  rw [weylReflection_e8SimpleRoot_zero_eq_muS, wallComp_eq_mul, sq] at hm0
  have hmh := wallComp_weylReflection_muTN_four_sq (hatAlpha_mem_affineRootPlus n)
  rw [← muTN_four_conj_muTN_muS n, wallComp_eq_mul, sq] at hmh
  have ht_conj : ∀ x, muTN n * (muTN 4 * (muTN n * x)) = muTN 4 * x := fun x ↦ by
    rw [← mul_assoc, ← mul_assoc, muTN_eq_muTVec_prefixOctet n, muTN_eq_muTVec_prefixOctet 4,
      muTVec_comm, ← muTN_eq_muTVec_prefixOctet n, ← muTN_eq_muTVec_prefixOctet 4,
      mul_assoc (muTN 4), muTN_mul_self, mul_one]
  have h44 : ∀ x, muTN 4 * (muTN 4 * x) = x := fun x ↦ by
    rw [← mul_assoc, muTN_mul_self 4, one_mul]
  have hprod_eq :
      fluxMonodromy (hatAlpha n)
          (mem_affineE8_of_mem_affineRootPlus (hatAlpha_mem_affineRootPlus n)) *
        fluxMonodromy (e8SimpleRoot 0) (mem_affineE8_of_mem_affineRootPlus ha1) =
      fluxMonodromy (halfFlux n) (halfFlux_mem_affineE8 n) := by
    rw [← fluxMonodromy_add]; congr 1; exact add_comm _ _
  rw [← hprod_eq, ← hmh, ← hm0]
  simp only [wallStack_cons_cons, wallStack_singleton, wallComp_eq_mul, sq, mul_assoc, h44,
    ht_conj]
theorem fluxMonodromy_four_alpha1_and_zsmul (l : ℤ) (x : dp9Lattice) :
    let h0 : e8SimpleRoot 0 ∈ affineE8Submodule :=
      e8Submodule_le_affineE8Submodule (e8SimpleRoot_mem 0)
    let M4 := fluxMonodromy (halfFlux 4) (halfFlux_mem_affineE8 4)
    M4.carrierEquiv rulingFiber = rulingFiber + 10 • ellipticFiber - 4 • e8SimpleRoot 0 ∧
      M4.carrierEquiv rulingSection = rulingSection + 6 • ellipticFiber - 4 • e8SimpleRoot 0 ∧
      (∀ i : Fin 8, M4.carrierEquiv (matterCurve i) =
        matterCurve i + 4 • ellipticFiber - 2 • e8SimpleRoot 0) ∧
      (fluxMonodromy (l • e8SimpleRoot 0) (affineE8Submodule.smul_mem l h0)).carrierEquiv x =
        x + (l * dp9Lattice.integralForm (e8SimpleRoot 0) x) • ellipticFiber -
          (l * dp9Lattice.integralForm ellipticFiber x) • e8SimpleRoot 0 +
          (l ^ 2 * dp9Lattice.integralForm ellipticFiber x) • ellipticFiber := by
  intro h0 M4
  have hh4 : halfFlux 4 = (2 : ℤ) • e8SimpleRoot 0 := by
    rw [halfFlux, hatAlpha_eq_cases.1, two_zsmul]
  have hM4 : M4 = fluxMonodromy ((2 : ℤ) • e8SimpleRoot 0) (affineE8Submodule.smul_mem 2 h0) := by
    dsimp [M4]; congr 1
  have hn0 : dp9Lattice.integralNorm (e8SimpleRoot 0) = -2 := by
    rw [integralNorm_apply, integralForm_e8SimpleRoot]; decide
  have hgen : ∀ (m : ℤ) (y : dp9Lattice),
      (fluxMonodromy (m • e8SimpleRoot 0) (affineE8Submodule.smul_mem m h0)).carrierEquiv y =
        y + (m * dp9Lattice.integralForm (e8SimpleRoot 0) y) • ellipticFiber -
          (m * dp9Lattice.integralForm ellipticFiber y) • e8SimpleRoot 0 +
          (m ^ 2 * dp9Lattice.integralForm ellipticFiber y) • ellipticFiber := fun m y ↦ by
    rw [fluxMonodromy_carrierEquiv_apply, integralNorm_zsmul_eq, hn0]
    have hd : m ^ 2 * (-2) / 2 = -m ^ 2 := by omega
    rw [hd, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, smul_smul]; module
  have hpF : dp9Lattice.integralForm (e8SimpleRoot 0) rulingFiber = 1 := by
    rw [e8SimpleRoot_zero]; simp [map_sub, LinearMap.sub_apply]
  have hpS : dp9Lattice.integralForm (e8SimpleRoot 0) rulingSection = -1 := by
    rw [e8SimpleRoot_zero]; simp [map_sub, LinearMap.sub_apply]
  have hpM : ∀ i, dp9Lattice.integralForm (e8SimpleRoot 0) (matterCurve i) = 0 := fun i ↦ by
    rw [e8SimpleRoot_zero]; simp [map_sub, LinearMap.sub_apply]
  refine ⟨?_, ?_, fun i ↦ ?_, hgen l x⟩
  · rw [hM4, hgen 2 rulingFiber, dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_rulingFiber_ellipticFiber, hpF]; module
  · rw [hM4, hgen 2 rulingSection, dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_rulingSection_ellipticFiber, hpS]; module
  · rw [hM4, hgen 2 (matterCurve i), dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_matterCurve_ellipticFiber, hpM i]; module
theorem fluxMonodromy_example3_curves_and_apply (x : dp9Lattice) :
    let M3 := fluxMonodromy (halfFlux 3) (halfFlux_mem_affineE8 3)
    exampleFlux 3 =
        4 • rulingSection - 2 • rulingFiber - 2 • matterCurve 6 - 2 • matterCurve 7 ∧
      M3.carrierEquiv rulingFiber = rulingFiber + 8 • ellipticFiber - exampleFlux 3 ∧
      M3.carrierEquiv rulingSection = rulingSection + 5 • ellipticFiber - exampleFlux 3 ∧
      (∀ i : Fin 8, M3.carrierEquiv (matterCurve i) =
        matterCurve i + (if i.val < 6 then (3 : ℤ) else 4) • ellipticFiber - halfFlux 3) ∧
      M3.carrierEquiv x =
        x + dp9Lattice.integralForm (halfFlux 3) x • ellipticFiber -
          dp9Lattice.integralForm ellipticFiber x • halfFlux 3 +
          (3 * dp9Lattice.integralForm ellipticFiber x) • ellipticFiber := by
  intro M3
  have hh3 : halfFlux 3 = 2 • rulingSection - rulingFiber - matterCurve 6 - matterCurve 7 := by
    rw [halfFlux, hatAlpha_eq_cases.2.1, hatAlpha3, e8SimpleRoot_zero, two_nsmul]; abel
  have hn3 : dp9Lattice.integralNorm (halfFlux 3) / 2 = -3 := by
    rw [hh3, dp9Lattice_integralNorm_apply]; simp [Fin.sum_univ_eight]
  have hgen : ∀ y : dp9Lattice, M3.carrierEquiv y =
      y + dp9Lattice.integralForm (halfFlux 3) y • ellipticFiber -
        dp9Lattice.integralForm ellipticFiber y • halfFlux 3 +
        (3 * dp9Lattice.integralForm ellipticFiber y) • ellipticFiber := fun y ↦ by
    dsimp [M3]; rw [fluxMonodromy_carrierEquiv_apply, hn3, neg_mul, neg_smul, sub_neg_eq_add]
  have hpF : dp9Lattice.integralForm (halfFlux 3) rulingFiber = 2 := by
    rw [hh3]; simp [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply]
  have hpS : dp9Lattice.integralForm (halfFlux 3) rulingSection = -1 := by
    rw [hh3]; simp [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply]
  refine ⟨by rw [exampleFlux, hh3]; module, ?_, ?_, fun i ↦ ?_, hgen x⟩
  · rw [hgen rulingFiber, hpF, dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_rulingFiber_ellipticFiber, exampleFlux]; module
  · rw [hgen rulingSection, hpS, dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_rulingSection_ellipticFiber, exampleFlux]; module
  · have hp : dp9Lattice.integralForm (halfFlux 3) (matterCurve i) =
        if i.val < 6 then 0 else 1 := by
      fin_cases i <;>
        (rw [hh3]; simp [map_sub, map_nsmul, LinearMap.sub_apply, LinearMap.smul_apply])
    rw [hgen (matterCurve i), hp, dp9Lattice.isSymm_integralForm.eq ellipticFiber,
      integralForm_matterCurve_ellipticFiber]; split_ifs <;> module

/-- Invariant flavor sublattice $\Lambda_n = \mathcal{F}_n^\perp \cap \Lambda_{E_8}$. -/
noncomputable def invFlavorSubmodule (n : Fin 5) : Submodule ℤ dp9Lattice :=
  e8Submodule ⊓ LinearMap.ker (dp9Lattice.integralForm (halfFlux n))
theorem mem_invFlavorSubmodule_iff (n : Fin 5) (x : dp9Lattice) :
    x ∈ invFlavorSubmodule n ↔ x ∈ e8Submodule ∧ dp9Lattice.integralForm (halfFlux n) x = 0 := by
  rfl
theorem mem_invFlavorSubmodule_iff_fixed (n : Fin 5) {x : dp9Lattice} (hx : x ∈ e8Submodule) :
    x ∈ invFlavorSubmodule n ↔
      (fluxMonodromy (halfFlux n) (halfFlux_mem_affineE8 n)).carrierEquiv x = x := by
  rw [mem_invFlavorSubmodule_iff, and_iff_right hx,
    fluxMonodromy_fixes_iff_ortho (halfFlux n) (halfFlux_mem_affineE8 n) hx, map_nsmul,
    LinearMap.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]; omega

private noncomputable def e7FromInt : (Fin 7 → ℤ) →ₗ[ℤ] typeE₇RootLattice where
  toFun f := ⟨fun i ↦ (f i : ℚ), (mem_typeE₇RootLattice_carrier_iff _).mpr fun i ↦ ⟨f i, rfl⟩⟩
  map_add' _ _ := by ext1; ext i; simp
  map_smul' _ _ := by ext1; ext i; simp
private noncomputable def e7TargetBasis : Module.Basis (Fin 7) ℤ typeE₇RootLattice :=
  (Pi.basisFun ℤ (Fin 7)).map (LinearEquiv.ofBijective e7FromInt ⟨fun _ _ hfg ↦ by
    ext i; exact Int.cast_injective (α := ℚ) (congr_fun (congrArg Subtype.val hfg) i), fun x ↦
    ⟨fun i ↦ Classical.choose (((mem_typeE₇RootLattice_carrier_iff _).mp x.2) i),
      by ext1; ext i
         exact Classical.choose_spec (((mem_typeE₇RootLattice_carrier_iff _).mp x.2) i)⟩⟩)
private theorem gramMatrix_e7TargetBasis :
    typeE₇RootLattice.gramMatrix e7TargetBasis = CartanMatrix.E 7 := by
  have hb : ∀ i : Fin 7, (e7TargetBasis i : Fin 7 → ℚ) = typeE₇SimpleRoot i := fun i ↦ by
    ext j; simp [e7TargetBasis, e7FromInt, Pi.single_apply, typeE₇SimpleRoot_apply]
  ext i j; apply Int.cast_injective (α := ℚ)
  rw [gramMatrix_apply, integralForm_cast, hb i, hb j, form_typeE₇SimpleRoot_typeE₇SimpleRoot]
private noncomputable def mkInvFlavorBasis (n : Fin 5) (roots : Fin 7 → dp9Lattice)
    (C : Fin 7 → Fin 8 → ℤ) (proj : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ))
    (hroot : ∀ j, roots j = ∑ k : Fin 8, C j k • e8SimpleRoot k)
    (hortho : ∀ j,
      ∑ k : Fin 8, C j k * dp9Lattice.integralForm (halfFlux n) (e8SimpleRoot k) = 0)
    (hright : ∀ j, proj (C j) = Pi.single j 1)
    (hleft : ∀ c : Fin 8 → ℤ,
      ∑ k : Fin 8, c k * dp9Lattice.integralForm (halfFlux n) (e8SimpleRoot k) = 0 →
        ∀ k : Fin 8, c k = ∑ j : Fin 7, proj c j * C j k) :
    Module.Basis (Fin 7) ℤ (invFlavorSubmodule n) := by
  have hm : ∀ j, roots j ∈ invFlavorSubmodule n := fun j ↦ by
    rw [mem_invFlavorSubmodule_iff, hroot j]
    refine ⟨Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (e8SimpleRoot_mem k), ?_⟩
    simp only [map_sum, map_zsmul, zsmul_eq_mul, Int.cast_id]; exact hortho j
  let fwd : invFlavorSubmodule n →ₗ[ℤ] (Fin 7 → ℤ) :=
    proj.comp (e8SimpleRootBasis.equivFun.toLinearMap.comp (Submodule.inclusion inf_le_left))
  let bwd : (Fin 7 → ℤ) →ₗ[ℤ] invFlavorSubmodule n :=
    { toFun := fun f ↦ ⟨∑ j : Fin 7, f j • roots j,
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hm j)⟩
      map_add' := fun _ _ ↦ by ext1; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext1; simp [mul_smul, Finset.smul_sum] }
  refine (Pi.basisFun ℤ (Fin 7)).map (LinearEquiv.ofLinearMap bwd fwd ?_ ?_)
  · ext x : 1; have hxE8 := ((mem_invFlavorSubmodule_iff n x.1).mp x.2).1
    set c := e8SimpleRootBasis.equivFun ⟨x.1, hxE8⟩
    have hx_sum : x.1 = ∑ k : Fin 8, c k • e8SimpleRoot k := by
      have h := congrArg Subtype.val
        (e8SimpleRootBasis.equivFun.symm_apply_apply ⟨x.1, hxE8⟩).symm
      rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum] at h
      exact h.trans (Finset.sum_congr rfl fun k _ ↦ by simp [c])
    have hc0 :
        ∑ k : Fin 8, c k * dp9Lattice.integralForm (halfFlux n) (e8SimpleRoot k) = 0 := by
      have hx0 := ((mem_invFlavorSubmodule_iff n x.1).mp x.2).2
      rw [hx_sum] at hx0; simpa [map_sum, map_zsmul] using hx0
    ext1; change ∑ j : Fin 7, proj c j • roots j = x.1
    simp only [hroot, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm, hx_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_smul, ← hleft c hc0 k]
  · ext i j
    have hbwd : Submodule.inclusion inf_le_left (bwd (Pi.single i 1)) =
        e8SimpleRootBasis.equivFun.symm (C i) := by
      ext1; change (bwd (Pi.single i 1) : dp9Lattice) =
        (e8SimpleRootBasis.equivFun.symm (C i) : dp9Lattice)
      simp [bwd, Pi.single_apply, hroot i, Module.Basis.equivFun_symm_apply]
    change proj (e8SimpleRootBasis.equivFun
      (Submodule.inclusion inf_le_left (bwd (Pi.single i 1)))) j = (Pi.single i 1 : Fin 7 → ℤ) j
    rw [hbwd, e8SimpleRootBasis.equivFun.apply_symm_apply, hright i]
private theorem coe_mkInvFlavorBasis (n : Fin 5) (roots : Fin 7 → dp9Lattice)
    (C : Fin 7 → Fin 8 → ℤ) (proj : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ)) (h1) (h2) (h3) (h4)
    (j : Fin 7) : (mkInvFlavorBasis n roots C proj h1 h2 h3 h4 j : dp9Lattice) = roots j := by
  simp [mkInvFlavorBasis, Pi.single_apply]
private theorem span_of_invBasis {n : Fin 5} (b : Module.Basis (Fin 7) ℤ (invFlavorSubmodule n))
    (roots : Fin 7 → dp9Lattice) (hb : ∀ j, (b j : dp9Lattice) = roots j) :
    invFlavorSubmodule n = Submodule.span ℤ (Set.range roots) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · have h := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
    rw [Submodule.coe_sum] at h; rw [show x = _ from h]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [SetLike.val_smul, hb j]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩; rw [← hb j]; exact (b j).2
private noncomputable def negRestrictIso {n : Fin 5}
    (b0 : Module.Basis (Fin 7) ℤ (invFlavorSubmodule n))
    {W : Type*} [AddCommGroup W] [Module ℚ W] {L : IntegralLattice W}
    (bT : Module.Basis (Fin 7) ℤ L)
    (hG : ∀ i j, -dp9Lattice.integralForm (b0 i : dp9Lattice) (b0 j : dp9Lattice) =
      L.gramMatrix bT i j) :
    Isometry (-(dp9Lattice.restrict (invFlavorSubmodule n))) L := by
  let b : Module.Basis (Fin 7) ℤ ↥(dp9Lattice.restrict (invFlavorSubmodule n)) :=
    b0.map (dp9Lattice.restrictCarrierEquiv (invFlavorSubmodule n))
  refine Isometry.ofGramMatrixEq
    (b : Module.Basis (Fin 7) ℤ ↥(-(dp9Lattice.restrict (invFlavorSubmodule n)))) bT ?_
  ext i j; rw [gramMatrix_neg, Matrix.neg_apply, gramMatrix_apply]
  simpa [b, integralForm_restrictCarrierEquiv] using hG i j

/-- Ordered simple-root tuple for $\Lambda_{n=4}$. -/
noncomputable def invFlavorRoots4 : Fin 7 → dp9Lattice :=
  ![e8SimpleRoot 7,
    e8SimpleRoot 0 + e8SimpleRoot 1 + 2 • e8SimpleRoot 2 + 2 • e8SimpleRoot 3 + e8SimpleRoot 4,
    e8SimpleRoot 6, e8SimpleRoot 5, e8SimpleRoot 4, e8SimpleRoot 3, e8SimpleRoot 1]
/-- Ordered simple-root tuple for $\Lambda_{n=3}$ ($E_6$ then $A_1$). -/
noncomputable def invFlavorRoots3 : Fin 7 → dp9Lattice :=
  ![e8SimpleRoot 1, e8SimpleRoot 7, e8SimpleRoot 0 + e8SimpleRoot 1 + 2 • e8SimpleRoot 2 +
      3 • e8SimpleRoot 3 + 2 • e8SimpleRoot 4 + e8SimpleRoot 5,
    e8SimpleRoot 6, e8SimpleRoot 5, e8SimpleRoot 4, e8SimpleRoot 2]
/-- Ordered simple-root tuple for $\Lambda_{n=2}$. -/
noncomputable def invFlavorRoots2 : Fin 7 → dp9Lattice :=
  ![e8SimpleRoot 6, e8SimpleRoot 7, e8SimpleRoot 0 + e8SimpleRoot 1 + e8SimpleRoot 2 +
      2 • e8SimpleRoot 3 + 2 • e8SimpleRoot 4 + 2 • e8SimpleRoot 5 + e8SimpleRoot 6,
    e8SimpleRoot 2, e8SimpleRoot 3, e8SimpleRoot 1, e8SimpleRoot 4]
/-- Ordered simple-root tuple for $\Lambda_{n=1}$. -/
noncomputable def invFlavorRoots1 : Fin 7 → dp9Lattice :=
  ![e8SimpleRoot 0 + e8SimpleRoot 2 + e8SimpleRoot 3 + e8SimpleRoot 4 + e8SimpleRoot 5 +
      e8SimpleRoot 6 + e8SimpleRoot 7,
    e8SimpleRoot 2, e8SimpleRoot 1, e8SimpleRoot 3, e8SimpleRoot 4, e8SimpleRoot 5, e8SimpleRoot 6]

private def mat4 : Fin 7 → Fin 8 → ℤ :=
  ![![0,0,0,0,0,0,0,1], ![1,1,2,2,1,0,0,0], ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,1,0,0],
    ![0,0,0,0,1,0,0,0], ![0,0,0,1,0,0,0,0], ![0,1,0,0,0,0,0,0]]
private def mat3 : Fin 7 → Fin 8 → ℤ :=
  ![![0,1,0,0,0,0,0,0], ![0,0,0,0,0,0,0,1], ![1,1,2,3,2,1,0,0], ![0,0,0,0,0,0,1,0],
    ![0,0,0,0,0,1,0,0], ![0,0,0,0,1,0,0,0], ![0,0,1,0,0,0,0,0]]
private def mat2 : Fin 7 → Fin 8 → ℤ :=
  ![![0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1], ![1,1,1,2,2,2,1,0], ![0,0,1,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0], ![0,1,0,0,0,0,0,0], ![0,0,0,0,1,0,0,0]]
private def mat1 : Fin 7 → Fin 8 → ℤ :=
  ![![1,0,1,1,1,1,1,1], ![0,0,1,0,0,0,0,0], ![0,1,0,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
    ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,0,0,1,0]]
private def proj4 : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun c := ![c 7, c 0, c 6, c 5, c 4 - c 0, c 3 - 2 * c 0, c 1 - c 0]
  map_add' _ _ := by ext j; fin_cases j <;> simp <;> ring
  map_smul' _ _ := by ext j; fin_cases j <;> simp <;> ring
private def proj3 : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun c := ![c 1 - c 0, c 7, c 0, c 6, c 5 - c 0, c 4 - 2 * c 0, c 2 - 2 * c 0]
  map_add' _ _ := by ext j; fin_cases j <;> simp <;> ring
  map_smul' _ _ := by ext j; fin_cases j <;> simp <;> ring
private def proj2 : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun c := ![c 6 - c 0, c 7, c 0, c 2 - c 0, c 3 - 2 * c 0, c 1 - c 0, c 4 - 2 * c 0]
  map_add' _ _ := by ext j; fin_cases j <;> simp <;> ring
  map_smul' _ _ := by ext j; fin_cases j <;> simp <;> ring
private def proj1 : (Fin 8 → ℤ) →ₗ[ℤ] (Fin 7 → ℤ) where
  toFun c := ![c 0, c 2 - c 0, c 1, c 3 - c 0, c 4 - c 0, c 5 - c 0, c 6 - c 0]
  map_add' _ _ := by ext j; fin_cases j <;> simp <;> ring
  map_smul' _ _ := by ext j; fin_cases j <;> simp <;> ring
private noncomputable def basis4 : Module.Basis (Fin 7) ℤ (invFlavorSubmodule 4) :=
  mkInvFlavorBasis 4 invFlavorRoots4 mat4 proj4
    (fun j ↦ by (fin_cases j <;> simp [invFlavorRoots4, mat4, Fin.sum_univ_eight]); module)
    (fun j ↦ by fin_cases j <;> simp [mat4, halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight])
    (fun j ↦ by ext l; fin_cases j <;> fin_cases l <;> decide) fun c hc k ↦ by
      simp [halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight] at hc
      fin_cases k <;> simp [proj4, mat4, Fin.sum_univ_seven] <;> omega
private noncomputable def basis3 : Module.Basis (Fin 7) ℤ (invFlavorSubmodule 3) :=
  mkInvFlavorBasis 3 invFlavorRoots3 mat3 proj3
    (fun j ↦ by (fin_cases j <;> simp [invFlavorRoots3, mat3, Fin.sum_univ_eight]); module)
    (fun j ↦ by fin_cases j <;> simp [mat3, halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight])
    (fun j ↦ by ext l; fin_cases j <;> fin_cases l <;> decide) fun c hc k ↦ by
      simp [halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight] at hc
      fin_cases k <;> simp [proj3, mat3, Fin.sum_univ_seven] <;> omega
private noncomputable def basis2 : Module.Basis (Fin 7) ℤ (invFlavorSubmodule 2) :=
  mkInvFlavorBasis 2 invFlavorRoots2 mat2 proj2
    (fun j ↦ by (fin_cases j <;> simp [invFlavorRoots2, mat2, Fin.sum_univ_eight]); module)
    (fun j ↦ by fin_cases j <;> simp [mat2, halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight])
    (fun j ↦ by ext l; fin_cases j <;> fin_cases l <;> decide) fun c hc k ↦ by
      simp [halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight] at hc
      fin_cases k <;> simp [proj2, mat2, Fin.sum_univ_seven] <;> omega
private noncomputable def basis1 : Module.Basis (Fin 7) ℤ (invFlavorSubmodule 1) :=
  mkInvFlavorBasis 1 invFlavorRoots1 mat1 proj1
    (fun j ↦ by fin_cases j <;> simp [invFlavorRoots1, mat1, Fin.sum_univ_eight])
    (fun j ↦ by fin_cases j <;> simp [mat1, halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight])
    (fun j ↦ by ext l; fin_cases j <;> fin_cases l <;> decide) fun c hc k ↦ by
      simp [halfFlux_pair_e8SimpleRoot, Fin.sum_univ_eight] at hc
      (fin_cases k <;> simp [proj1, mat1, Fin.sum_univ_seven]); omega
private theorem coe_basis4 (j : Fin 7) : (basis4 j : dp9Lattice) = invFlavorRoots4 j :=
  coe_mkInvFlavorBasis _ _ _ _ _ _ _ _ j
private theorem coe_basis3 (j : Fin 7) : (basis3 j : dp9Lattice) = invFlavorRoots3 j :=
  coe_mkInvFlavorBasis _ _ _ _ _ _ _ _ j
private theorem coe_basis2 (j : Fin 7) : (basis2 j : dp9Lattice) = invFlavorRoots2 j :=
  coe_mkInvFlavorBasis _ _ _ _ _ _ _ _ j
private theorem coe_basis1 (j : Fin 7) : (basis1 j : dp9Lattice) = invFlavorRoots1 j :=
  coe_mkInvFlavorBasis _ _ _ _ _ _ _ _ j
theorem invFlavorSubmodule_eq_span :
    invFlavorSubmodule 4 = Submodule.span ℤ (Set.range invFlavorRoots4) ∧
      invFlavorSubmodule 3 = Submodule.span ℤ (Set.range invFlavorRoots3) ∧
      invFlavorSubmodule 2 = Submodule.span ℤ (Set.range invFlavorRoots2) ∧
      invFlavorSubmodule 1 = Submodule.span ℤ (Set.range invFlavorRoots1) :=
  ⟨span_of_invBasis basis4 invFlavorRoots4 coe_basis4,
    span_of_invBasis basis3 invFlavorRoots3 coe_basis3,
    span_of_invBasis basis2 invFlavorRoots2 coe_basis2,
    span_of_invBasis basis1 invFlavorRoots1 coe_basis1⟩

/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{n=4})$ with $E_7$. -/
noncomputable def invFlavor4IsometryE7 :
    Isometry (-(dp9Lattice.restrict (invFlavorSubmodule 4))) typeE₇RootLattice :=
  negRestrictIso basis4 e7TargetBasis fun i j ↦ by
    rw [gramMatrix_e7TargetBasis, coe_basis4, coe_basis4]
    fin_cases i <;> fin_cases j <;>
      simp [invFlavorRoots4, map_add, map_nsmul, integralForm_e8SimpleRoot, CartanMatrix.E]
private def gram3 : Fin 7 → Fin 7 → ℤ :=
  ![![2,0,-1,0,0,0,0], ![0,2,0,-1,0,0,0], ![-1,0,2,-1,0,0,0], ![0,-1,-1,2,-1,0,0],
    ![0,0,0,-1,2,-1,0], ![0,0,0,0,-1,2,0], ![0,0,0,0,0,0,2]]
/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{n=3})$ with
$E_6 \oplus A_1$. -/
noncomputable def invFlavor3IsometryE6AddA1 :
    Isometry (-(dp9Lattice.restrict (invFlavorSubmodule 3)))
      (typeE₆RootLattice.orthogonalSum (typeARootLattice 1)) := by
  let b : Module.Basis (Fin 6 ⊕ Fin 1) ℤ ↥(dp9Lattice.restrict (invFlavorSubmodule 3)) :=
    (basis3.map (dp9Lattice.restrictCarrierEquiv (invFlavorSubmodule 3))).reindex
      (finSumFinEquiv (m := 6) (n := 1)).symm
  let bTarget := orthogonalSumBasis typeE₆RootLattice (typeARootLattice 1)
    typeE₆SimpleRootBasis (typeASimpleRootBasis 1)
  refine Isometry.ofGramMatrixEq
    (b : Module.Basis (Fin 6 ⊕ Fin 1) ℤ ↥(-(dp9Lattice.restrict (invFlavorSubmodule 3))))
    bTarget ?_
  rw [gramMatrix_neg, gramMatrix_orthogonalSum, gramMatrix_typeE₆SimpleRootBasis,
    gramMatrix_typeASimpleRootBasis]
  have hL : ∀ i j : Fin 7, -dp9Lattice.integralForm (invFlavorRoots3 i) (invFlavorRoots3 j) =
      gram3 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [gram3, invFlavorRoots3, map_add, map_nsmul, integralForm_e8SimpleRoot, CartanMatrix.E]
  have hR : ∀ s t : Fin 6 ⊕ Fin 1, gram3 (finSumFinEquiv s) (finSumFinEquiv t) =
      Matrix.fromBlocks (CartanMatrix.E 6) 0 0 (CartanMatrix.A 1) s t := fun s t ↦ by
    rcases s with i | i <;> rcases t with j | j <;> fin_cases i <;> fin_cases j <;> decide
  ext s t; rw [Matrix.neg_apply, gramMatrix_apply]
  have hb : ∀ u, b u = dp9Lattice.restrictCarrierEquiv (invFlavorSubmodule 3)
      (basis3 (finSumFinEquiv u)) := fun u ↦ by simp [b]
  change -(dp9Lattice.restrict (invFlavorSubmodule 3)).integralForm (b s) (b t) = _
  rw [hb s, hb t, integralForm_restrictCarrierEquiv, coe_basis3, coe_basis3, hL, hR]
/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{n=2})$ with $D_7$. -/
noncomputable def invFlavor2IsometryD7 :
    Isometry (-(dp9Lattice.restrict (invFlavorSubmodule 2))) (checkerboardLattice 7) :=
  negRestrictIso basis2 (checkerboardSimpleRootBasis 7 (by omega)) fun i j ↦ by
    rw [gramMatrix_checkerboardSimpleRootBasis, coe_basis2, coe_basis2]
    fin_cases i <;> fin_cases j <;> simp [invFlavorRoots2, map_add, map_nsmul,
      integralForm_e8SimpleRoot, CartanMatrix.E, CartanMatrix.D]
/-- Canonical `TauCeti.IntegralLattice.Isometry` identifying $-(\Lambda_{n=1})$ with $E_7$. -/
noncomputable def invFlavor1IsometryE7 :
    Isometry (-(dp9Lattice.restrict (invFlavorSubmodule 1))) typeE₇RootLattice :=
  negRestrictIso basis1 e7TargetBasis fun i j ↦ by
    rw [gramMatrix_e7TargetBasis, coe_basis1, coe_basis1]
    fin_cases i <;> fin_cases j <;>
      simp [invFlavorRoots1, map_add, integralForm_e8SimpleRoot, CartanMatrix.E]

/-! ### 4. Section 5.8: Geometric IR Duality and Local Seiberg Duality -/

theorem hatAlpha1_mem_e8RootPlus : hatAlpha1 ∈ e8RootPlus := by
  rw [← hatAlpha_eq_cases.2.2.2]; exact hatAlpha_mem_e8RootPlus (by decide)
theorem hatAlpha1_integralNorm : dp9Lattice.integralNorm hatAlpha1 = -2 :=
  ((mem_e8RootPlus_iff hatAlpha1).mp hatAlpha1_mem_e8RootPlus).2.1
theorem seibergDuality_flux_and_monodromy :
    let w := weylReflection hatAlpha1 hatAlpha1_integralNorm
    w.carrierEquiv (halfFlux 1) = e8SimpleRoot 0 ∧
      w.carrierEquiv (exampleFlux 1) = (2 : ℤ) • e8SimpleRoot 0 ∧
      w * fluxMonodromy (halfFlux 1) (halfFlux_mem_affineE8 1) * w =
        fluxMonodromy (e8SimpleRoot 0) (e8Submodule_le_affineE8Submodule (e8SimpleRoot_mem 0)) ∧
      Submodule.map w.carrierEquiv.toLinearMap (invFlavorSubmodule 1) = invFlavorSubmodule 4 := by
  intro w
  have hhalf : w.carrierEquiv (halfFlux 1) = e8SimpleRoot 0 := by
    dsimp [w]; rw [weylReflection_carrierEquiv_apply, halfFlux, hatAlpha_eq_cases.2.2.2]
    have hp : dp9Lattice.integralForm hatAlpha1 (e8SimpleRoot 0 + hatAlpha1) = -1 := by
      rw [e8SimpleRoot_zero, hatAlpha1]; simp [dp9Lattice_integralForm_apply, Fin.sum_univ_eight]
    rw [hp, neg_one_smul]; abel
  have hbE := e8Submodule_le_affineE8Submodule
    ((mem_e8RootPlus_iff hatAlpha1).mp hatAlpha1_mem_e8RootPlus).1
  have hconj := weylReflection_conj_fluxMonodromy hbE hatAlpha1_integralNorm
    (halfFlux 1) (halfFlux_mem_affineE8 1)
  refine ⟨hhalf, by rw [exampleFlux, map_zsmul, hhalf], by dsimp [w]; rw [hconj]; congr 1, ?_⟩
  have hwE8 : ∀ y ∈ e8Submodule, w.carrierEquiv y ∈ e8Submodule := fun y hy ↦ by
    dsimp [w]; rw [weylReflection_carrierEquiv_apply]
    exact e8Submodule.add_mem hy
      (e8Submodule.smul_mem _ ((mem_e8RootPlus_iff hatAlpha1).mp hatAlpha1_mem_e8RootPlus).1)
  have hww : ∀ y, w.carrierEquiv (w.carrierEquiv y) = y := fun y ↦ by
    have h := congrArg (fun f ↦ f.carrierEquiv y)
      (weylReflection_mul_self hatAlpha1 hatAlpha1_integralNorm)
    rw [dp9Isom_mul_carrierEquiv, dp9Isom_one_carrierEquiv] at h; exact h
  have hh4 : halfFlux 4 = (2 : ℤ) • e8SimpleRoot 0 := by
    rw [halfFlux, hatAlpha_eq_cases.1, two_zsmul]
  ext x; rw [Submodule.mem_map]; constructor
  · rintro ⟨y, hy, hyx⟩; have hx : x = w.carrierEquiv y := hyx.symm; subst hx
    obtain ⟨hyE8, hy0⟩ := (mem_invFlavorSubmodule_iff 1 y).mp hy
    rw [mem_invFlavorSubmodule_iff 4]; refine ⟨hwE8 y hyE8, ?_⟩
    rw [hh4, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id, ← hhalf,
      w.carrierEquiv_map_integralForm, hy0, mul_zero]
  · intro hx; obtain ⟨hxE8, hx0⟩ := (mem_invFlavorSubmodule_iff 4 x).mp hx
    rw [hh4, map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, Int.cast_id] at hx0
    refine ⟨w.carrierEquiv x, ?_, hww x⟩
    rw [mem_invFlavorSubmodule_iff 1]; refine ⟨hwE8 x hxE8, ?_⟩
    rw [← hww (halfFlux 1), w.carrierEquiv_map_integralForm, hhalf]; omega
theorem exists_support_pair_of_bitHalfWeight_eq_one {v : evenBitVectors}
    (hv : bitHalfWeight v = 1) :
    ∃ i j : Fin 8, i < j ∧ ∀ k : Fin 8, v.1 k = 1 ↔ k = i ∨ k = j := by
  have hbv : ∀ k : Fin 8, bitVal (v.1 k) = if v.1 k = 1 then 1 else 0 := fun k ↦ by
    rcases zmod2_eq_zero_or_one (v.1 k) with h | h <;> simp [h]
  have h2 := two_mul_bitHalfWeight v; rw [hv] at h2; simp only [hbv, Finset.sum_boole] at h2
  have hcard : (Finset.univ.filter fun k : Fin 8 ↦ v.1 k = 1).card = 2 := by
    exact_mod_cast h2.symm
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ k : Fin 8, v.1 k = 1 ↔ k = a ∨ k = b := fun k ↦ by
    simpa using Finset.ext_iff.mp hs k
  exact if hlt : a < b then ⟨a, b, hlt, hmem⟩
    else ⟨b, a, lt_of_le_of_ne (not_lt.mp hlt) hab.symm, fun k ↦ (hmem k).trans or_comm⟩
private theorem weylReflection_comm_of_carrierEquiv_pm (f : Isometry dp9Lattice dp9Lattice)
    {b : dp9Lattice} (hnorm : dp9Lattice.integralNorm b = -2)
    (hpm : f.carrierEquiv b = b ∨ f.carrierEquiv b = -b) :
    weylReflection b hnorm * f = f * weylReflection b hnorm := by
  apply dp9Isom_ext; intro x
  simp only [dp9Isom_mul_carrierEquiv, weylReflection_carrierEquiv_apply, map_add, map_zsmul,
    ← f.carrierEquiv_map_integralForm b x]
  rcases hpm with hb | hb <;> simp [hb, smul_neg, neg_smul]
theorem localSeibergDuality_weight_two {v : evenBitVectors} {i j : Fin 8} (hij : i ≠ j)
    (hsupp : ∀ k : Fin 8, v.1 k = 1 ↔ k = i ∨ k = j) :
    let hnorm : dp9Lattice.integralNorm (matterCurve j - matterCurve i) = -2 := by
      rw [integralNorm_apply]; simp [map_sub, LinearMap.sub_apply, hij, hij.symm]
    let w := weylReflection (matterCurve j - matterCurve i) hnorm
    muS * muTVec v * muS = w * muTVec v * muS * muTVec v ∧
      w * muS = muS * w ∧ w * muTVec v = muTVec v * w ∧ w * muTN 4 = muTN 4 * w := by
  intro hnorm w
  have hv_eq : v = pairOctet i j hij := by
    ext k; rw [pairOctet_apply]
    rcases zmod2_eq_zero_or_one (v.1 k) with h0 | h1
    · have hnot : ¬ (k = i ∨ k = j) := fun h ↦ zero_ne_one (h0 ▸ (hsupp k).mpr h)
      rw [h0]; simp [hnot]
    · rw [h1]; simp [(hsupp k).mp h1]
  have hterm : ∀ k : Fin 8,
      bitVal (v.1 k) = (if k = i then 1 else 0) + (if k = j then 1 else 0) := fun k ↦ by
    rw [hv_eq, pairOctet_apply]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]
  have hsum : ∑ k : Fin 8, bitVal (v.1 k) • matterCurve k = matterCurve i + matterCurve j := by
    have hs : ∀ a : Fin 8, matterCurve a = ∑ k : Fin 8, (if k = a then (1 : ℤ) else 0) •
        matterCurve k := fun a ↦ by simp
    rw [hs i, hs j, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← add_smul, ← hterm k]
  have hhw : bitHalfWeight v = 1 := by
    have h2 := two_mul_bitHalfWeight v
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h2; omega
  have hi1 : v.1 i = 1 := (hsupp i).mpr (Or.inl rfl)
  have hj1 : v.1 j = 1 := (hsupp j).mpr (Or.inr rfl)
  have hb_d8 : matterCurve j - matterCurve i ∈ d8Submodule := by
    rw [mem_d8Submodule_iff]; simp [map_sub, LinearMap.sub_apply]
  have hw_s := weylReflection_comm_of_carrierEquiv_pm muS hnorm (Or.inl (by simp [map_sub]))
  have hw_tv := weylReflection_comm_of_carrierEquiv_pm (muTVec v) hnorm (Or.inr (by
    rw [map_sub, muTVec_carrierEquiv_matterCurve, muTVec_carrierEquiv_matterCurve]
    simp only [hi1, hj1, ↓reduceIte]; abel))
  refine ⟨?_, hw_s, hw_tv, weylReflection_comm_muTN_four hb_d8 hnorm⟩
  have hweyl := (weylReflection_eq_muTVec_muS_muTVec v).1
  have hr_eq : affineRootPlusOfVec v = rulingSection - matterCurve i - matterCurve j := by
    rw [affineRootPlusOfVec_eq, hhw, sub_self, zero_smul, add_zero, hsum]; abel
  have hassoc : w * muTVec v * muS * muTVec v = w * (muTVec v * muS * muTVec v) := by
    simp only [mul_assoc]
  rw [hassoc, ← hweyl]; refine dp9Isom_eq_of_basis ?_ ?_ fun k ↦ ?_
  · simp only [dp9Isom_mul_carrierEquiv, muS_carrierEquiv_rulingFiber,
      muTVec_carrierEquiv_rulingSection, hhw, one_smul, hsum, weylReflection_carrierEquiv_apply,
      hr_eq, w]; simp [map_sub, map_add, LinearMap.sub_apply, hij, hij.symm]; abel
  · simp [dp9Isom_mul_carrierEquiv, weylReflection_carrierEquiv_apply, hr_eq, w, map_sub,
      LinearMap.sub_apply]
  · simp only [dp9Isom_mul_carrierEquiv, muS_carrierEquiv_matterCurve,
      muTVec_carrierEquiv_matterCurve, weylReflection_carrierEquiv_apply, hr_eq, w]
    by_cases hki : k = i
    · subst hki; simp [hi1, map_sub, LinearMap.sub_apply, hij, hij.symm]; abel
    · by_cases hkj : k = j
      · subst hkj; simp [hj1, map_sub, LinearMap.sub_apply, hij, hij.symm]
      · have hk0 : v.1 k ≠ 1 := fun h1 ↦ (hsupp k).mp h1 |>.elim hki hkj
        simp [hk0, map_sub, LinearMap.sub_apply, Ne.symm hki, Ne.symm hkj]
theorem localSeibergDuality_muTN_one :
    let hnorm : dp9Lattice.integralNorm (d8SimpleRoot 0) = -2 := by
      rw [integralNorm_apply, integralForm_d8SimpleRoot]; decide
    muS * muTN 1 * muS = weylReflection (d8SimpleRoot 0) hnorm * muTN 1 * muS * muTN 1 := by
  intro hnorm
  have hsupp : ∀ k : Fin 8, (prefixOctet 1).1 k = 1 ↔ k = 0 ∨ k = 1 := by decide
  rw [muTN_eq_muTVec_prefixOctet 1,
    (localSeibergDuality_weight_two (v := prefixOctet 1) (i := 0) (j := 1) (by decide) hsupp).1]
  congr 3
theorem doubleSeiberg_unfolded_identity :
    muS * muTN 1 * muS * muTN 4 * muS * muTN 1 * muS * muTN 4 =
        muTN 1 * muS * muTN 4 * muS * muTVec (complementOctet 1) ∧
      wallStack [muS, muTN 1, muS, muTN 4, muS, muTN 1, muS, muTN 4] =
        wallStack [muTN 1, muS, muTN 4, muS, muTVec (complementOctet 1)] := by
  have hsupp : ∀ k : Fin 8, (prefixOctet 1).1 k = 1 ↔ k = 0 ∨ k = 1 := by decide
  obtain ⟨hseib, hws, hwt1, hwt4⟩ :=
    localSeibergDuality_weight_two (v := prefixOctet 1) (i := 0) (j := 1) (by decide) hsupp
  set hnorm : dp9Lattice.integralNorm (matterCurve 1 - matterCurve 0) = -2 := by
    rw [integralNorm_apply]; simp [map_sub, LinearMap.sub_apply]
  set w := weylReflection (matterCurve 1 - matterCurve 0) hnorm
  rw [← muTN_eq_muTVec_prefixOctet 1] at hseib hwt1
  have hw2 : w * w = 1 := weylReflection_mul_self _ hnorm
  have ht14 : muTN 1 * muTN 4 = muTVec (complementOctet 1) := by
    rw [muTN_eq_muTVec_prefixOctet 1, muTN_eq_muTVec_prefixOctet 4, muTVec_mul, add_comm]; rfl
  have ht141 : muTN 1 * muTN 4 * muTN 1 = muTN 4 := by
    rw [muTN_eq_muTVec_prefixOctet 1, muTN_eq_muTVec_prefixOctet 4, muTVec_comm,
      ← muTN_eq_muTVec_prefixOctet 1, ← muTN_eq_muTVec_prefixOctet 4, mul_assoc,
      muTN_mul_self, mul_one]
  have hcs : ∀ x, muS * (w * x) = w * (muS * x) := fun x ↦ by rw [← mul_assoc, ← hws, mul_assoc]
  have hct1 : ∀ x, muTN 1 * (w * x) = w * (muTN 1 * x) := fun x ↦ by
    rw [← mul_assoc, ← hwt1, mul_assoc]
  have hct4 : ∀ x, muTN 4 * (w * x) = w * (muTN 4 * x) := fun x ↦ by
    rw [← mul_assoc, ← hwt4, mul_assoc]
  have hwwx : ∀ x, w * (w * x) = x := fun x ↦ by rw [← mul_assoc, hw2, one_mul]
  have hpull : ∀ x, w * (muTN 1 * (muS * (muTN 1 * (muTN 4 * (w * x))))) =
      muTN 1 * (muS * (muTN 1 * (muTN 4 * x))) := fun x ↦ by rw [hct4, hct1, hcs, hct1, hwwx]
  have h1 : muS * muTN 1 * muS * muTN 4 * muS * muTN 1 * muS * muTN 4 =
      muTN 1 * muS * muTN 4 * muS * muTVec (complementOctet 1) := by
    calc
      muS * muTN 1 * muS * muTN 4 * muS * muTN 1 * muS * muTN 4 =
          (muS * muTN 1 * muS) * muTN 4 * (muS * muTN 1 * muS) * muTN 4 := by
        simp only [mul_assoc]
      _ = w * (muTN 1 * (muS * (muTN 1 * (muTN 4 *
            (w * (muTN 1 * (muS * (muTN 1 * muTN 4)))))))) := by rw [hseib]; simp only [mul_assoc]
      _ = muTN 1 * muS * (muTN 1 * muTN 4 * muTN 1) * muS * (muTN 1 * muTN 4) := by
        rw [hpull]; simp only [mul_assoc]
      _ = muTN 1 * muS * muTN 4 * muS * muTVec (complementOctet 1) := by rw [ht141, ht14]
  have his := inv_eq_of_mul_eq_one_right muS_mul_self
  have hit := fun k ↦ inv_eq_of_mul_eq_one_right (muTN_mul_self k)
  have hic := inv_eq_of_mul_eq_one_right (muTVec_mul_self (complementOctet 1))
  have h2 := congrArg Inv.inv h1
  simp only [mul_inv_rev, his, hit, hic, mul_assoc] at h2
  exact ⟨h1, by
    simpa only [wallStack_cons_cons, wallStack_singleton, wallComp_eq_mul, mul_assoc] using h2⟩

/-! ### 5. Appendix A: KK-Shifts and Field-Theory Fugacity Basis Change -/

theorem fluxMonodromy_zsmul_halfFlux_e8 (n : Fin 5) (q : ℤ) {g : dp9Lattice}
    (hg : g ∈ affineE8Submodule) :
    (fluxMonodromy (q • halfFlux n)
        (affineE8Submodule.smul_mem q (halfFlux_mem_affineE8 n))).carrierEquiv g =
        g + (q * dp9Lattice.integralForm (halfFlux n) g) • ellipticFiber ∧
      ((fluxMonodromy (q • halfFlux n)
          (affineE8Submodule.smul_mem q (halfFlux_mem_affineE8 n))).carrierEquiv g :
          Fin 10 → ℚ) =
        (g : Fin 10 → ℚ) +
          ((q : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val),
            weightMap g i) • (ellipticFiber : Fin 10 → ℚ) := by
  have h1 : (fluxMonodromy (q • halfFlux n)
      (affineE8Submodule.smul_mem q (halfFlux_mem_affineE8 n))).carrierEquiv g =
      g + (q * dp9Lattice.integralForm (halfFlux n) g) • ellipticFiber := by
    rw [fluxMonodromy_carrierEquiv_of_mem_affineE8 _ _ hg, map_zsmul, LinearMap.smul_apply,
      zsmul_eq_mul, Int.cast_id]
  refine ⟨h1, ?_⟩
  rw [h1, Submodule.coe_add, SetLike.val_smul, ← halfFlux_integralForm_eq_sum_weightMap n hg]
  ext j; simp [zsmul_eq_mul]
theorem fluxMonodromy_simpleRoot_shifts (n : Fin 5) (hn0 : n ≠ 0) (q : ℤ) (k : Fin 8) :
    (fluxMonodromy (q • halfFlux n)
      (affineE8Submodule.smul_mem q (halfFlux_mem_affineE8 n))).carrierEquiv (e8SimpleRoot k) =
      e8SimpleRoot k +
        (match n.val, k.val with
          | 1, 0 => -q | 1, 7 => q | 2, 0 => -2 * q | 2, 5 => q
          | 3, 0 => -3 * q | 3, 3 => q | 4, 0 => -4 * q | 4, 2 => 2 * q | _, _ => 0) •
          ellipticFiber := by
  have hkE := e8Submodule_le_affineE8Submodule (e8SimpleRoot_mem k)
  rw [(fluxMonodromy_zsmul_halfFlux_e8 n q hkE).1, halfFlux_pair_e8SimpleRoot]; congr 1; congr 1
  fin_cases n
  · exact absurd rfl hn0
  all_goals fin_cases k <;> simp <;> ring

/-- Additive/logarithmic weight-fugacity pairing $\sum_{i=1}^8 \lambda_i V_i$. -/
def weightFugacityPairing {V : Type*} [AddCommGroup V] [Module ℚ V]
    (w : Fin 8 → ℚ) (v : Fin 8 → V) : V := ∑ i : Fin 8, w i • v i
/-- Adapted flavor fugacities $V_i = U_i - \frac{1}{4}\sum_{j=1}^8 U_j$. -/
def adaptedFugacity {V : Type*} [AddCommGroup V] [Module ℚ V] (U : Fin 8 → V) (i : Fin 8) : V :=
  U i - (1 / 4 : ℚ) • ∑ j : Fin 8, U j
/-- Field-theory old-basis fugacity shift under flux $q\mathcal{F}_n$. -/
def oldFugacityShift {V : Type*} [AddCommGroup V]
    (n : Fin 5) (q : ℤ) (Fold : V) (U : Fin 8 → V) (i : Fin 8) : V :=
  if i.val < 2 * n.val then U i + (q * (2 * (n.val : ℤ) - 4)) • Fold
  else U i + (2 * (n.val : ℤ) * q) • Fold
theorem weightFugacityPairing_e8SimpleRoot {V : Type*} [AddCommGroup V] [Module ℚ V]
    (v : Fin 8 → V) :
    weightFugacityPairing (weightMap (e8SimpleRoot 0)) v = -(1 / 2 : ℚ) • ∑ i : Fin 8, v i ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 1)) v = v 6 - v 7 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 2)) v = v 6 + v 7 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 3)) v = v 5 - v 6 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 4)) v = v 4 - v 5 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 5)) v = v 3 - v 4 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 6)) v = v 2 - v 3 ∧
      weightFugacityPairing (weightMap (e8SimpleRoot 7)) v = v 1 - v 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weightFugacityPairing, weightMap_e8SimpleRoot_zero, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [basicFluxTubeWeight_apply]
  all_goals
    rw [weightFugacityPairing, e8SimpleRoot_apply, affineE8SimpleRoot_def]
    simp [Fin.sum_univ_eight, Pi.single_apply, sub_eq_add_neg, add_comm]
theorem kkShift_fugacity_agrees_with_monodromy {V : Type*} [AddCommGroup V] [Module ℚ V]
    (n : Fin 5) (q : ℤ) (Fold : V) (U : Fin 8 → V) :
    let Fnew : V := -Fold
    let V0 := adaptedFugacity U
    let V1 := adaptedFugacity (oldFugacityShift n q Fold U)
    (∀ i : Fin 8, V1 i = if i.val < 2 * n.val then V0 i + (4 * q) • Fnew else V0 i) ∧
      (∀ w : Fin 8 → ℚ, weightFugacityPairing w V1 = weightFugacityPairing w V0 +
          ((q : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), w i) •
            ((4 : ℤ) • Fnew)) ∧
      (∀ g ∈ affineE8Submodule, weightFugacityPairing (weightMap g) V1 =
        weightFugacityPairing (weightMap g) V0 +
          (q * dp9Lattice.integralForm (halfFlux n) g) • ((4 : ℤ) • Fnew)) := by
  intro Fnew V0 V1
  have hadapt : ∀ i : Fin 8,
      V1 i = if i.val < 2 * n.val then V0 i + (4 * q) • Fnew else V0 i := fun i ↦ by
    have hz : ∀ (m : ℤ) (x : V), m • x = (m : ℚ) • x := fun m x ↦
      (Int.cast_smul_eq_zsmul ℚ m x).symm
    have hsum : ∑ j : Fin 8, oldFugacityShift n q Fold U j =
        (∑ j : Fin 8, U j) + ((8 : ℚ) * (n.val : ℚ) * (q : ℚ)) • Fold := by
      fin_cases n <;> simp only [oldFugacityShift, Fin.sum_univ_eight, Fin.isValue,
        Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, hz] <;>
        (push_cast; module)
    dsimp only [V1, V0, Fnew, adaptedFugacity]; rw [hsum]; dsimp only [oldFugacityShift]
    split_ifs <;> (simp only [hz]; push_cast; module)
  have hweight : ∀ w : Fin 8 → ℚ, weightFugacityPairing w V1 = weightFugacityPairing w V0 +
      ((q : ℚ) * ∑ i ∈ Finset.univ.filter (fun i : Fin 8 ↦ i.val < 2 * n.val), w i) •
        ((4 : ℤ) • Fnew) := fun w ↦ by
    simp only [weightFugacityPairing, hadapt]
    have hterm : ∀ i : Fin 8,
        w i • (if i.val < 2 * n.val then V0 i + (4 * q) • Fnew else V0 i) =
          w i • V0 i +
            (if i.val < 2 * n.val then (w i * (q : ℚ)) • ((4 : ℤ) • Fnew) else 0) := fun i ↦ by
      split_ifs with h
      · rw [smul_add, mul_smul (w i) (q : ℚ)]; congr 1; congr 1
        rw [← Int.cast_smul_eq_zsmul ℚ (4 * q) Fnew, ← Int.cast_smul_eq_zsmul ℚ 4 Fnew,
          smul_smul]
        push_cast; ring_nf
      · simp
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    congr 1; rw [← Finset.sum_smul, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨hadapt, hweight, fun g hg ↦ ?_⟩
  rw [hweight (weightMap g), ← halfFlux_integralForm_eq_sum_weightMap n hg]; congr 1
  rw [← Int.cast_smul_eq_zsmul ℚ (q * dp9Lattice.integralForm (halfFlux n) g)]; push_cast; rfl

/-- Unconditional non-degenerate witness for `theorem_5_1_flux_monodromy` on the non-zero even
flux $\mathcal{F}_4 = 4 \alpha_1 \in 2 \Lambda_{E_8}$. -/
theorem theorem_5_1_flux_monodromy_witness :
    let F : evenE8FluxSubmodule := ⟨exampleFlux 4, exampleFlux_mem_evenE8FluxSubmodule (by decide)⟩
    let M := Additive.toMul (evenFluxMonodromyHom F)
    (F : dp9Lattice) ≠ 0 ∧ M ≠ 1 ∧ ¬ IsOfFinOrder M ∧
      M ∈ geometricFluxAutomorphismSubgroup ∧
      (∀ d ∈ e8Submodule, M.carrierEquiv d = d ↔ dp9Lattice.integralForm F.1 d = 0) := by
  intro F M
  have hFne : (F : dp9Lattice) ≠ 0 := fun h0 ↦ by
    have h0' := congr_fun (congrArg weightMap h0) 0
    have hw := (weightMap_halfFlux_and_exampleFlux 4 0).2
    simp only [F, map_zero, Pi.zero_apply] at h0' hw
    exact absurd (h0'.symm.trans hw) (by norm_num)
  have h51 := theorem_5_1_flux_monodromy F
  have hne1 : M ≠ 1 := fun h1 ↦ hFne (Subtype.ext (by
      simpa [F, M] using evenFluxMonodromyHom_injective (by simpa [M] using h1 :
        evenFluxMonodromyHom F = evenFluxMonodromyHom 0)))
  have hinf : ¬ IsOfFinOrder M := by
    have hM : M = fluxMonodromy (halfFlux 4)
        (e8Submodule_le_affineE8Submodule (halfFlux_mem_e8Submodule (by decide))) := by
      simpa [M, F, exampleFlux] using
        toMul_evenFluxMonodromyHom_two_smul (halfFlux 4) (halfFlux_mem_e8Submodule (by decide))
    have hhne : halfFlux 4 ≠ 0 := fun h0 ↦ hFne (by simp [F, exampleFlux, h0])
    rw [hM]; exact (fluxMonodromy_ne_one_and_not_isOfFinOrder
      (halfFlux_mem_e8Submodule (by decide)) hhne).2
  exact ⟨hFne, hne1, hinf, h51.2.1, h51.2.2.1⟩

end Papers.arxiv_2608_21238
