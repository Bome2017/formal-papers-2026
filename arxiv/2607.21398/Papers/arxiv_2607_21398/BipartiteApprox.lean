module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianqiang Li, Zhuowei Liu, "A Hard-Core
   Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation", arXiv:2607.21398,
   https://arxiv.org/abs/2607.21398. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21398.HardCore
public import Mathlib.Data.ZMod.Basic

import PaperLib.GroupTheory.FreeGroup.HallSeparability
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Bipartite Sofic Approximation of the Free Group $F_2$

This module formalizes Section 4 of Xianqiang Li and Zhuowei Liu's
*"A Hard-Core Subshift Whose Sofic Mean Dimension Depends on the Sofic Approximation"*
(`arXiv:2607.21398v1`, `math.DS`):

1. The parity homomorphism `parityHom` from $F_2 = \langle a, b \rangle$ onto
   $\mathbb{Z}/2\mathbb{Z}$ and finiteness of its quotient.
2. Residual finiteness construction of a decreasing chain `residualSubgroupChain` of finite-index
   normal subgroups $N_n \triangleleft F_2$ contained in $\ker \chi$ with trivial intersection,
   together with the quotient action homomorphism `sigmaBip` on `Fin (dBip n)` forming a
   homomorphic sofic approximation (`isHomSoficApprox_sigmaBip`).
3. Bipartition of $F_2 / N_n$ into even and odd parity classes (`bipEvenFinset`, `bipOddFinset`)
   exchanged by both generators, yielding
   $\alpha(\mathcal{G}_{\sigma_n^{\mathrm{bip}}}) = |V_n| / 2$
   (`actionGraphIndepNum_sigmaBip`), asymptotic independence ratio $q_{\Sigma_{\mathrm{bip}}} = 1/2$
   (`indepRatioLimsup_sigmaBip`), and $\mathrm{mdim}_{\Sigma_{\mathrm{bip}}}(X_{\mathrm{hc}}) = 1/2$
   (`soficMeanDim_sigmaBip`).

## Main declarations

- `Papers.arxiv_2607_21398.parityHom`, `Papers.arxiv_2607_21398.parityHom_of`,
  `Papers.arxiv_2607_21398.parityHom_surjective`,
  `Papers.arxiv_2607_21398.finite_quotient_parityHom_ker`,
  `Papers.arxiv_2607_21398.finiteIndex_parityHom_ker`: parity homomorphism and finite index of
  its kernel.
- `Papers.arxiv_2607_21398.residualSubgroupChain`,
  `Papers.arxiv_2607_21398.residualSubgroupChain_normal`,
  `Papers.arxiv_2607_21398.residualSubgroupChain_finiteIndex`,
  `Papers.arxiv_2607_21398.residualSubgroupChain_antitone`,
  `Papers.arxiv_2607_21398.residualSubgroupChain_le_ker`,
  `Papers.arxiv_2607_21398.iInter_residualSubgroupChain`: residual chain of finite-index normal
  subgroups inside $\ker \chi$.
- `Papers.arxiv_2607_21398.dBip`, `Papers.arxiv_2607_21398.bipEquiv`,
  `Papers.arxiv_2607_21398.sigmaBip`,
  `Papers.arxiv_2607_21398.isHomSoficApprox_sigmaBip`: bipartite quotient homomorphic sofic
  approximation.
- `Papers.arxiv_2607_21398.quotientParityHom`, `Papers.arxiv_2607_21398.bipEvenFinset`,
  `Papers.arxiv_2607_21398.bipOddFinset`, `Papers.arxiv_2607_21398.even_dBip`,
  `Papers.arxiv_2607_21398.actionGraphIndepNum_sigmaBip`,
  `Papers.arxiv_2607_21398.indepRatioLimsup_sigmaBip`,
  `Papers.arxiv_2607_21398.soficMeanDim_sigmaBip`: bipartite independence number and mean
  dimension evaluation.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2607.21398v1`):

- Section 4 (`lem:residual-chain`): `parityHom`, `residualSubgroupChain`, `dBip`, `bipEquiv`,
  `sigmaBip`, `isHomSoficApprox_sigmaBip`.
- Section 4 (`prop:bip-alpha`): `quotientParityHom`, `bipEvenFinset`, `bipOddFinset`, `even_dBip`,
  `actionGraphIndepNum_sigmaBip`, `actionGraphIndepNum_sigmaBip_div`, `indepRatioLimsup_sigmaBip`,
  `soficMeanDim_sigmaBip`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2607_21398

/-! ### 1. Parity homomorphism -/

section ParityHom

/-- The parity homomorphism $\chi : F_2 \to \mathbb{Z}/2\mathbb{Z}$ sending each generator
`FreeGroup.of j` to `1` in `Multiplicative (ZMod 2)`. -/
def parityHom : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
  FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)

theorem parityHom_def :
    parityHom = FreeGroup.lift (fun _ : Fin 2 ↦ Multiplicative.ofAdd (1 : ZMod 2)) := by rfl

@[simp, grind =]
theorem parityHom_of (j : Fin 2) :
    parityHom (FreeGroup.of j) = Multiplicative.ofAdd (1 : ZMod 2) := by
  rw [parityHom_def, FreeGroup.lift_apply_of]

private lemma eq_zero_or_one_zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma eq_one_or_ofAdd_one (z : Multiplicative (ZMod 2)) :
    z = 1 ∨ z = Multiplicative.ofAdd (1 : ZMod 2) := by
  rcases eq_zero_or_one_zmod_two (Multiplicative.toAdd z) with hz | hz
  · left
    apply Multiplicative.toAdd.injective
    simpa using hz
  · right
    apply Multiplicative.toAdd.injective
    simpa using hz

theorem parityHom_surjective : Function.Surjective parityHom := by
  intro z
  rcases eq_one_or_ofAdd_one z with rfl | rfl
  · exact ⟨1, map_one parityHom⟩
  · exact ⟨FreeGroup.of 0, parityHom_of 0⟩

theorem finite_quotient_parityHom_ker : Finite (FreeGroup (Fin 2) ⧸ parityHom.ker) := by
  let e : (FreeGroup (Fin 2) ⧸ parityHom.ker) ≃* Multiplicative (ZMod 2) :=
    QuotientGroup.quotientKerEquivOfSurjective parityHom parityHom_surjective
  have hfin : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.ofAdd
  exact Finite.of_equiv (Multiplicative (ZMod 2)) e.symm.toEquiv

theorem finiteIndex_parityHom_ker : parityHom.ker.FiniteIndex := by
  have : Finite (FreeGroup (Fin 2) ⧸ parityHom.ker) := finite_quotient_parityHom_ker
  exact Subgroup.finiteIndex_of_finite_quotient

end ParityHom

/-! ### 2. Residual finite-index chain and bipartite quotient approximation -/

section ResidualChain

private theorem exists_surjective_freeGroupTwo :
    ∃ f : ℕ → FreeGroup (Fin 2), Function.Surjective f := by
  have : Countable (FreeGroup (Fin 2)) :=
    Function.Injective.countable FreeGroup.toWord_injective
  exact exists_surjective_nat (FreeGroup (Fin 2))

private noncomputable def enumFreeGroupTwo : ℕ → FreeGroup (Fin 2) :=
  Classical.choose exists_surjective_freeGroupTwo

private theorem enumFreeGroupTwo_surjective : Function.Surjective enumFreeGroupTwo :=
  Classical.choose_spec exists_surjective_freeGroupTwo

private noncomputable def sepSubgroupAt (g : FreeGroup (Fin 2)) :
    FiniteIndexNormalSubgroup (FreeGroup (Fin 2)) :=
  let instRF : Group.ResiduallyFinite (FreeGroup (Fin 2)) :=
    IsFreeGroup.residuallyFinite (FreeGroup (Fin 2))
  let _ := Classical.propDecidable
  if hg : g ≠ 1 then
    Classical.choose (@Group.exists_finiteIndexNormalSubgroup_notMem _ _ instRF g hg)
  else ⟨⊤, inferInstance, inferInstance⟩

private theorem notMem_sepSubgroupAt {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    g ∉ (sepSubgroupAt g).toSubgroup := by
  let instRF : Group.ResiduallyFinite (FreeGroup (Fin 2)) :=
    IsFreeGroup.residuallyFinite (FreeGroup (Fin 2))
  let _ := Classical.propDecidable
  change g ∉ (if h : g ≠ 1 then
      Classical.choose (@Group.exists_finiteIndexNormalSubgroup_notMem _ _ instRF g h)
    else ⟨⊤, inferInstance, inferInstance⟩).toSubgroup
  split_ifs
  exact Classical.choose_spec
    (@Group.exists_finiteIndexNormalSubgroup_notMem _ _ instRF g hg)

private noncomputable def residualSepSubgroup (m : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  (sepSubgroupAt (enumFreeGroupTwo m)).toSubgroup

private theorem residualSepSubgroup_normal (m : ℕ) : (residualSepSubgroup m).Normal :=
  (sepSubgroupAt (enumFreeGroupTwo m)).isNormal'

private theorem residualSepSubgroup_finiteIndex (m : ℕ) :
    (residualSepSubgroup m).FiniteIndex :=
  (sepSubgroupAt (enumFreeGroupTwo m)).isFiniteIndex'

private theorem notMem_residualSepSubgroup_of_ne_one {g : FreeGroup (Fin 2)} (hg : g ≠ 1) :
    ∃ m : ℕ, g ∉ residualSepSubgroup m := by
  obtain ⟨m, hm⟩ := enumFreeGroupTwo_surjective g
  refine ⟨m, ?_⟩
  rw [residualSepSubgroup, hm]
  exact notMem_sepSubgroupAt hg

/-- Decreasing sequence `N_n` of finite-index normal subgroups of `FreeGroup (Fin 2)` contained
in `parityHom.ker` with trivial intersection. -/
noncomputable def residualSubgroupChain (n : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  (⨅ m : Fin (n + 1), residualSepSubgroup m.1) ⊓ parityHom.ker

private theorem residualSubgroupChain_def (n : ℕ) :
    residualSubgroupChain n =
      (⨅ m : Fin (n + 1), residualSepSubgroup m.1) ⊓ parityHom.ker := by rfl

theorem residualSubgroupChain_normal (n : ℕ) : (residualSubgroupChain n).Normal := by
  rw [residualSubgroupChain_def]
  have hiInf : (⨅ m : Fin (n + 1), residualSepSubgroup m.1).Normal :=
    ⟨fun x hx y ↦ Subgroup.mem_iInf.mpr fun m ↦
      (residualSepSubgroup_normal m.1).conj_mem _ (Subgroup.mem_iInf.mp hx m) y⟩
  have hker : parityHom.ker.Normal := inferInstance
  exact ⟨fun x hx y ↦ ⟨hiInf.conj_mem _ hx.1 y, hker.conj_mem _ hx.2 y⟩⟩

theorem residualSubgroupChain_finiteIndex (n : ℕ) : (residualSubgroupChain n).FiniteIndex := by
  rw [residualSubgroupChain_def]
  have hsep : ∀ m : Fin (n + 1), (residualSepSubgroup m.1).FiniteIndex :=
    fun m ↦ residualSepSubgroup_finiteIndex m.1
  have hiInf : (⨅ m : Fin (n + 1), residualSepSubgroup m.1).FiniteIndex :=
    Subgroup.finiteIndex_iInf hsep
  have hker : parityHom.ker.FiniteIndex := finiteIndex_parityHom_ker
  let f : Bool → Subgroup (FreeGroup (Fin 2)) :=
    fun b ↦ if b then (⨅ m : Fin (n + 1), residualSepSubgroup m.1) else parityHom.ker
  have hf : ∀ b : Bool, (f b).FiniteIndex := fun b ↦ by
    cases b
    · exact hker
    · exact hiInf
  have heq : (⨅ m : Fin (n + 1), residualSepSubgroup m.1) ⊓ parityHom.ker = ⨅ b : Bool, f b := by
    rw [iInf_bool_eq]
    dsimp [f]
  rw [heq]
  exact Subgroup.finiteIndex_iInf hf

theorem residualSubgroupChain_antitone : Antitone residualSubgroupChain := by
  intro n₁ n₂ hle
  rw [residualSubgroupChain_def, residualSubgroupChain_def]
  refine inf_le_inf_right parityHom.ker (le_iInf fun m ↦ ?_)
  exact iInf_le _ (m.castLE (Nat.succ_le_succ hle))

theorem residualSubgroupChain_le_ker (n : ℕ) : residualSubgroupChain n ≤ parityHom.ker := by
  rw [residualSubgroupChain_def]
  exact inf_le_right

theorem iInter_residualSubgroupChain :
    (⋂ n : ℕ, (residualSubgroupChain n : Set (FreeGroup (Fin 2)))) = {1} := by
  ext g
  simp only [Set.mem_iInter, SetLike.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro hg
    by_contra hne
    obtain ⟨m, hm⟩ := notMem_residualSepSubgroup_of_ne_one hne
    have hgm := hg m
    rw [residualSubgroupChain_def] at hgm
    exact hm (Subgroup.mem_iInf.mp hgm.1 ⟨m, Nat.lt_succ_self m⟩)
  · rintro rfl n
    exact (residualSubgroupChain n).one_mem

theorem finite_quotient_residualSubgroupChain (n : ℕ) :
    Finite (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) := by
  have : (residualSubgroupChain n).FiniteIndex := residualSubgroupChain_finiteIndex n
  exact Subgroup.finiteIndex_iff_finite_quotient.mp this

/-- Quotient cardinality $d_n = [F_2 : N_n] = \lvert F_2 / N_n \rvert$. -/
noncomputable def dBip (n : ℕ) : ℕ :=
  Nat.card (FreeGroup (Fin 2) ⧸ residualSubgroupChain n)

theorem dBip_def (n : ℕ) : dBip n = Nat.card (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) := by
  rfl

theorem dBip_pos (n : ℕ) : 0 < dBip n := by
  have : Finite (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) :=
    finite_quotient_residualSubgroupChain n
  rw [dBip_def]
  exact Nat.card_pos

/-- Chosen equivalence between the quotient $F_2 / N_n$ and `Fin (dBip n)`. -/
noncomputable def bipEquiv (n : ℕ) :
    (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) ≃ Fin (dBip n) :=
  let _ : Finite (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) :=
    finite_quotient_residualSubgroupChain n
  Finite.equivFinOfCardEq (dBip_def n).symm

/-- Left translation action $\sigma_n^{\mathrm{bip}} : F_2 \to \mathrm{Sym}(\mathrm{Fin}(d_n))$
conjugated from the quotient $F_2 / N_n$ via `bipEquiv n`. -/
noncomputable def sigmaBip (n : ℕ) : FreeGroup (Fin 2) →* Equiv.Perm (Fin (dBip n)) :=
  (bipEquiv n).permCongrHom.toMonoidHom.comp
    (MulAction.toPermHom (FreeGroup (Fin 2)) (FreeGroup (Fin 2) ⧸ residualSubgroupChain n))

theorem sigmaBip_def (n : ℕ) :
    sigmaBip n = (bipEquiv n).permCongrHom.toMonoidHom.comp
      (MulAction.toPermHom (FreeGroup (Fin 2)) (FreeGroup (Fin 2) ⧸ residualSubgroupChain n)) := by
  rfl

@[simp, grind =]
theorem sigmaBip_apply (n : ℕ) (g : FreeGroup (Fin 2)) (k : Fin (dBip n)) :
    sigmaBip n g k = bipEquiv n (g • (bipEquiv n).symm k) := by
  rw [sigmaBip_def]
  simp [Equiv.permCongrHom_coe, Equiv.permCongr_apply]

theorem sigmaBip_bipEquiv (n : ℕ) (g : FreeGroup (Fin 2))
    (q : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) :
    sigmaBip n g (bipEquiv n q) = bipEquiv n (g • q) := by
  rw [sigmaBip_apply, Equiv.symm_apply_apply]

private theorem infinite_freeGroup_two : Infinite (FreeGroup (Fin 2)) := by
  let φ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ℤ)
  have hinj : Function.Injective (fun k : ℕ ↦ (FreeGroup.of (0 : Fin 2)) ^ k) := by
    intro k₁ k₂ heq
    have hφ : φ ((FreeGroup.of (0 : Fin 2)) ^ k₁) = φ ((FreeGroup.of (0 : Fin 2)) ^ k₂) :=
      congrArg φ heq
    simp only [φ, map_pow, FreeGroup.lift_apply_of] at hφ
    have hadd := congrArg Multiplicative.toAdd hφ
    simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at hadd
    exact Nat.cast_injective hadd
  exact Infinite.of_injective _ hinj

/-- The left-translation quotient actions `sigmaBip` form a homomorphic sofic approximation
of `FreeGroup (Fin 2)`. -/
theorem isHomSoficApprox_sigmaBip : IsHomSoficApprox dBip sigmaBip := by
  have : Infinite (FreeGroup (Fin 2)) := infinite_freeGroup_two
  refine isHomSoficApprox_of_infinite dBip_pos fun g hg ↦ ?_
  have hnot : ∃ N : ℕ, g ∉ residualSubgroupChain N := by
    by_contra! hall
    have hmem : g ∈ ⋂ n : ℕ, (residualSubgroupChain n : Set (FreeGroup (Fin 2))) :=
      Set.mem_iInter.mpr hall
    rw [iInter_residualSubgroupChain, Set.mem_singleton_iff] at hmem
    exact hg hmem
  obtain ⟨N, hN⟩ := hnot
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hg_notMem : g ∉ residualSubgroupChain n :=
    fun hmem ↦ hN (residualSubgroupChain_antitone hn hmem)
  have hno_fix : ∀ k : Fin (dBip n), sigmaBip n g k ≠ k := by
    intro k hfix
    rw [sigmaBip_apply] at hfix
    have hsmul : g • (bipEquiv n).symm k = (bipEquiv n).symm k :=
      (bipEquiv n).injective (hfix.trans ((bipEquiv n).apply_symm_apply k).symm)
    obtain ⟨x, hx⟩ := Quotient.exists_rep ((bipEquiv n).symm k)
    change (x : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) = (bipEquiv n).symm k at hx
    rw [← hx] at hsmul
    change ((g * x : FreeGroup (Fin 2)) : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) =
      (x : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) at hsmul
    rw [QuotientGroup.eq] at hsmul
    have hconj : x * ((g * x)⁻¹ * x) * x⁻¹ ∈ residualSubgroupChain n :=
      (residualSubgroupChain_normal n).conj_mem _ hsmul x
    have hinv : g⁻¹ ∈ residualSubgroupChain n := by
      simpa [mul_assoc] using hconj
    exact hg_notMem (inv_inv g ▸ (residualSubgroupChain n).inv_mem hinv)
  have hflt : (Finset.univ.filter fun k : Fin (dBip n) ↦ sigmaBip n g k = k) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _
    exact hno_fix k
  rw [hflt, Finset.card_empty, Nat.cast_zero, zero_div]

theorem tendsto_dBip : Tendsto dBip atTop atTop :=
  isHomSoficApprox_sigmaBip.tendsto_deg

end ResidualChain

/-! ### 3. Bipartition and bipartite independence number -/

section BipartiteAlpha

/-- Descent $\widetilde{\chi} : F_2 / N_n \to \mathbb{Z}/2\mathbb{Z}$ of the parity
homomorphism along $N_n \le \ker \chi$. -/
noncomputable def quotientParityHom (n : ℕ) :
    (FreeGroup (Fin 2) ⧸ residualSubgroupChain n) → Multiplicative (ZMod 2) :=
  let _ : (residualSubgroupChain n).Normal := residualSubgroupChain_normal n
  QuotientGroup.lift (residualSubgroupChain n) parityHom (residualSubgroupChain_le_ker n)

theorem quotientParityHom_def (n : ℕ) :
    quotientParityHom n =
      let _ : (residualSubgroupChain n).Normal := residualSubgroupChain_normal n
      QuotientGroup.lift (residualSubgroupChain n) parityHom (residualSubgroupChain_le_ker n) := by
  rfl

@[simp, grind =]
theorem quotientParityHom_mk (n : ℕ) (g : FreeGroup (Fin 2)) :
    quotientParityHom n (g : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) = parityHom g := by
  let _ : (residualSubgroupChain n).Normal := residualSubgroupChain_normal n
  exact QuotientGroup.lift_mk (residualSubgroupChain n) (residualSubgroupChain_le_ker n) g

theorem quotientParityHom_smul (n : ℕ) (g : FreeGroup (Fin 2))
    (q : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) :
    quotientParityHom n (g • q) = parityHom g * quotientParityHom n q := by
  obtain ⟨x, hx⟩ := Quotient.exists_rep q
  change (x : FreeGroup (Fin 2) ⧸ residualSubgroupChain n) = q at hx
  rw [← hx]
  change quotientParityHom n ((g * x : FreeGroup (Fin 2)) :
    FreeGroup (Fin 2) ⧸ residualSubgroupChain n) = _
  rw [quotientParityHom_mk, quotientParityHom_mk, map_mul]

/-- Even parity class $L_n = \widetilde{\chi}^{-1}(0)$ transported to `Fin (dBip n)`. -/
noncomputable def bipEvenFinset (n : ℕ) : Finset (Fin (dBip n)) :=
  Finset.univ.filter fun k ↦ quotientParityHom n ((bipEquiv n).symm k) = 1

theorem bipEvenFinset_def (n : ℕ) :
    bipEvenFinset n =
      Finset.univ.filter fun k ↦ quotientParityHom n ((bipEquiv n).symm k) = 1 := by rfl

@[simp, grind =]
theorem mem_bipEvenFinset_iff (n : ℕ) (k : Fin (dBip n)) :
    k ∈ bipEvenFinset n ↔ quotientParityHom n ((bipEquiv n).symm k) = 1 := by
  simp [bipEvenFinset_def]

/-- Odd parity class $R_n = \widetilde{\chi}^{-1}(1)$ transported to `Fin (dBip n)`. -/
noncomputable def bipOddFinset (n : ℕ) : Finset (Fin (dBip n)) :=
  Finset.univ.filter fun k ↦
    quotientParityHom n ((bipEquiv n).symm k) = Multiplicative.ofAdd (1 : ZMod 2)

theorem bipOddFinset_def (n : ℕ) :
    bipOddFinset n =
      Finset.univ.filter fun k ↦
        quotientParityHom n ((bipEquiv n).symm k) = Multiplicative.ofAdd (1 : ZMod 2) := by rfl

@[simp, grind =]
theorem mem_bipOddFinset_iff (n : ℕ) (k : Fin (dBip n)) :
    k ∈ bipOddFinset n ↔
      quotientParityHom n ((bipEquiv n).symm k) = Multiplicative.ofAdd (1 : ZMod 2) := by
  simp [bipOddFinset_def]

private lemma ofAdd_one_mul_ofAdd_one :
    Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
  rw [← ofAdd_add]
  have h : (1 : ZMod 2) + 1 = 0 := by decide
  rw [h, ofAdd_zero]

private lemma ofAdd_one_ne_one : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
  intro h
  have h1 : (1 : ZMod 2) = 0 := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)
  exact absurd h1 (by decide)

theorem quotientParityHom_sigmaBip_of (n : ℕ) (j : Fin 2) (k : Fin (dBip n)) :
    quotientParityHom n ((bipEquiv n).symm (sigmaBip n (FreeGroup.of j) k)) =
      Multiplicative.ofAdd (1 : ZMod 2) * quotientParityHom n ((bipEquiv n).symm k) := by
  rw [sigmaBip_apply, Equiv.symm_apply_apply, quotientParityHom_smul, parityHom_of]

theorem sigmaBip_of_mem_bipOddFinset_iff (n : ℕ) (j : Fin 2) (k : Fin (dBip n)) :
    sigmaBip n (FreeGroup.of j) k ∈ bipOddFinset n ↔ k ∈ bipEvenFinset n := by
  rw [mem_bipOddFinset_iff, mem_bipEvenFinset_iff, quotientParityHom_sigmaBip_of]
  constructor
  · intro h
    rcases eq_one_or_ofAdd_one (quotientParityHom n ((bipEquiv n).symm k)) with hk | hk
    · exact hk
    · rw [hk, ofAdd_one_mul_ofAdd_one] at h
      exact absurd h.symm ofAdd_one_ne_one
  · intro hk
    rw [hk, mul_one]

theorem sigmaBip_of_mem_bipEvenFinset_iff (n : ℕ) (j : Fin 2) (k : Fin (dBip n)) :
    sigmaBip n (FreeGroup.of j) k ∈ bipEvenFinset n ↔ k ∈ bipOddFinset n := by
  rw [mem_bipEvenFinset_iff, mem_bipOddFinset_iff, quotientParityHom_sigmaBip_of]
  constructor
  · intro h
    rcases eq_one_or_ofAdd_one (quotientParityHom n ((bipEquiv n).symm k)) with hk | hk
    · rw [hk, mul_one] at h
      exact absurd h ofAdd_one_ne_one
    · exact hk
  · intro hk
    rw [hk, ofAdd_one_mul_ofAdd_one]

theorem disjoint_bipEvenFinset_bipOddFinset (n : ℕ) :
    Disjoint (bipEvenFinset n) (bipOddFinset n) := by
  rw [Finset.disjoint_left]
  intro k hkE hkO
  rw [mem_bipEvenFinset_iff] at hkE
  rw [mem_bipOddFinset_iff] at hkO
  exact ofAdd_one_ne_one (hkO.symm.trans hkE)

theorem bipEvenFinset_union_bipOddFinset (n : ℕ) :
    bipEvenFinset n ∪ bipOddFinset n = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_bipEvenFinset_iff, mem_bipOddFinset_iff, Finset.mem_univ,
    iff_true]
  exact eq_one_or_ofAdd_one _

theorem card_bipEvenFinset_eq_card_bipOddFinset (n : ℕ) :
    (bipEvenFinset n).card = (bipOddFinset n).card := by
  refine Finset.card_bij (fun k _ ↦ sigmaBip n (FreeGroup.of 0) k) ?_ ?_ ?_
  · intro k hk
    exact (sigmaBip_of_mem_bipOddFinset_iff n 0 k).mpr hk
  · intro k₁ _ k₂ _ heq
    exact (sigmaBip n (FreeGroup.of 0)).injective heq
  · intro v hv
    refine ⟨(sigmaBip n (FreeGroup.of 0))⁻¹ v, ?_, by simp⟩
    have hv' : sigmaBip n (FreeGroup.of 0) ((sigmaBip n (FreeGroup.of 0))⁻¹ v) ∈
        bipOddFinset n := by
      simpa using hv
    exact (sigmaBip_of_mem_bipOddFinset_iff n 0 _).mp hv'

theorem two_mul_card_bipEvenFinset (n : ℕ) : 2 * (bipEvenFinset n).card = dBip n := by
  have hcard : (bipEvenFinset n).card + (bipOddFinset n).card = dBip n := by
    rw [← Finset.card_union_of_disjoint (disjoint_bipEvenFinset_bipOddFinset n),
      bipEvenFinset_union_bipOddFinset, Finset.card_univ, Fintype.card_fin]
  rw [← card_bipEvenFinset_eq_card_bipOddFinset n] at hcard
  omega

theorem even_dBip (n : ℕ) : Even (dBip n) :=
  ⟨(bipEvenFinset n).card, by have := two_mul_card_bipEvenFinset n; omega⟩

theorem card_bipEvenFinset (n : ℕ) : (bipEvenFinset n).card = dBip n / 2 := by
  have := two_mul_card_bipEvenFinset n
  omega

theorem card_bipOddFinset (n : ℕ) : (bipOddFinset n).card = dBip n / 2 := by
  rw [← card_bipEvenFinset_eq_card_bipOddFinset n, card_bipEvenFinset]

theorem isActionGraphIndep_bipEvenFinset (n : ℕ) :
    IsActionGraphIndep (sigmaBip n) (bipEvenFinset n : Set (Fin (dBip n))) := by
  rw [isActionGraphIndep_iff]
  intro u hu v hv j heq
  have hu' : u ∈ bipEvenFinset n := Finset.mem_coe.mp hu
  have hv' : v ∈ bipEvenFinset n := Finset.mem_coe.mp hv
  have hv_odd : v ∈ bipOddFinset n :=
    heq ▸ (sigmaBip_of_mem_bipOddFinset_iff n j u).mpr hu'
  exact Finset.disjoint_left.mp (disjoint_bipEvenFinset_bipOddFinset n) hv' hv_odd

/-- The independence number of the action graph of `sigmaBip n` equals `dBip n / 2`. -/
theorem actionGraphIndepNum_sigmaBip (n : ℕ) : actionGraphIndepNum (sigmaBip n) = dBip n / 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨I, hI, hcard⟩ := exists_isActionGraphIndep_card_eq_indepNum (sigmaBip n)
    rw [← hcard]
    have hdisj : Disjoint (I.image (sigmaBip n (FreeGroup.of 0))) I :=
      (isActionGraphIndep_iff_disjoint_image.mp hI) 0
    have himg_card : (I.image (sigmaBip n (FreeGroup.of 0))).card = I.card :=
      Finset.card_image_of_injective I (sigmaBip n (FreeGroup.of 0)).injective
    have hsum_le : I.card + I.card ≤ dBip n := by
      calc I.card + I.card
          = (I.image (sigmaBip n (FreeGroup.of 0))).card + I.card := by rw [himg_card]
        _ = (I.image (sigmaBip n (FreeGroup.of 0)) ∪ I).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin (dBip n))).card :=
            Finset.card_le_univ _
        _ = dBip n := Fintype.card_fin (dBip n)
    omega
  · rw [← card_bipEvenFinset n]
    exact (isActionGraphIndep_bipEvenFinset n).card_le_indepNum

theorem actionGraphIndepNum_sigmaBip_div (n : ℕ) :
    (actionGraphIndepNum (sigmaBip n) : ℝ) / (dBip n : ℝ) = 1 / 2 := by
  rw [actionGraphIndepNum_sigmaBip n]
  obtain ⟨k, hk⟩ := even_dBip n
  have hd_pos : 0 < dBip n := dBip_pos n
  have hk_pos : 0 < k := by omega
  have hdiv : dBip n / 2 = k := by omega
  rw [hdiv, hk]
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  push_cast
  field_simp [hkR]
  ring

theorem indepRatioLimsup_sigmaBip : indepRatioLimsup dBip sigmaBip = 1 / 2 := by
  rw [indepRatioLimsup_def]
  simp_rw [actionGraphIndepNum_sigmaBip_div]
  exact Filter.limsup_const (1 / 2 : ℝ)

/-- The topological sofic mean dimension of the hard-core subshift `HardCoreSubshift 2` along
`sigmaBip` equals `1 / 2`. -/
theorem soficMeanDim_sigmaBip :
    Dynamics.soficMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dBip (fun n g ↦ sigmaBip n g) =
      ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  have hformula := (model_dimension_formula isHomSoficApprox_sigmaBip).1
  rwa [indepRatioLimsup_sigmaBip] at hformula

theorem soficMetricMeanDim_sigmaBip :
    Dynamics.soficMetricMeanDim (FreeGroup (Fin 2)) (HardCoreSubshift 2) dBip
        (fun n g ↦ sigmaBip n g) =
      ((ENNReal.ofReal (1 / 2) : ℝ≥0∞) : WithBot ℝ≥0∞) := by
  have hformula := (model_dimension_formula isHomSoficApprox_sigmaBip).2.2.2
  rwa [indepRatioLimsup_sigmaBip] at hformula

end BipartiteAlpha

end Papers.arxiv_2607_21398
