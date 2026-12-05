module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanming Luo, Hao Hu, "Reconstruction and
   Symmetry of Two-Token Graphs", arXiv:2610.14135, https://arxiv.org/abs/2610.14135v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_14135.TwinSwitch
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Quotient.Pi
import Mathlib.Tactic.FinCases

/-!
# Twin Transpositions, Switch Subgroup, and Induced Automorphisms

Formalization under standard Lean axioms of Section 9 ("Switch subgroup and induced automorphisms")
of Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- **Twin transposition subgroup (`\mathcal T_G`)**: `twinTranspositionSubgroup`,
  `cutSwapIso_conj`, `twinTranspositionSubgroup_normal`, `twinTranspositionHom`,
  `twinTranspositionHom_injective`, `twinTranspositionHom_range`,
  `natCard_twinTranspositionSubgroup`.
- **Switch module**: `switchHom`, `switchHom_injective`,
  `switchSubgroup`, `switchBlockVec`, `switchBlockSpan`, `switchHom_blockVec`,
  `switchHom_map_blockSpan`, `switchSubgroup_inf_induced`, `switchActionHom`, `switchHom_conj`,
  `twinTranspositionSubgroup_le_switchActionHom_ker`, `quotientSwitchActionHom`,
  `switchSubgroup_normal_in_induced`, `switchQuotientLinearEquiv`, `switchQuotientMulEquiv`,
  `finrank_switchQuotient`, `finrank_switchQuotient_eq_sub`.
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Finset Function

/-! ### 1. Twin Transposition Subgroup and Elementary Abelian Product Helper -/

section Helpers

private lemma isTwinTwoCut_of_mem {V : Type*} {G : SimpleGraph V} (S : twinTwoCuts G) :
    IsTwinTwoCut G S.1 := (mem_twinTwoCuts_iff G S.1).mp S.2

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

private lemma zmod2_add_ite_eq {G : Type*} [Group G] (g : G) (hg : g * g = 1) (a b : ZMod 2) :
    (if a + b = 1 then g else 1) = (if a = 1 then g else 1) * (if b = 1 then g else 1) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp [h11, h01, hg]

private lemma noncommProd_equiv {α β M : Type*} [Fintype α] [Fintype β] [Monoid M]
    (e : α ≃ β) (f : β → M)
    (comm : ((Finset.univ : Finset β) : Set β).Pairwise (Commute on f))
    (comm' : ((Finset.univ : Finset α) : Set α).Pairwise (Commute on (f ∘ e))) :
    (Finset.univ : Finset α).noncommProd (f ∘ e) comm' =
      (Finset.univ : Finset β).noncommProd f comm := by
  classical
  simp only [Finset.noncommProd]
  congr 1
  rw [← Finset.map_univ_equiv e, Finset.map_val, Multiset.map_map]
  rfl

private lemma noncommProd_map {α β M : Type*} [Monoid M] (s : Finset α) (e : α ↪ β)
    (f : β → M) (comm : (↑(s.map e) : Set β).Pairwise (Commute on f))
    (comm' : (s : Set α).Pairwise (Commute on (f ∘ e))) :
    (s.map e).noncommProd f comm = s.noncommProd (f ∘ e) comm' := by
  simp only [Finset.noncommProd, Finset.map_val, Multiset.map_map]

private lemma finite_connectedComponent {W : Type*} [Finite W] (H : SimpleGraph W) :
    Finite H.ConnectedComponent :=
  Finite.of_surjective H.connectedComponentMk fun C ↦ by
    obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨v, rfl⟩

private lemma finite_twinTwoCuts {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (twinTwoCuts G) := by
  have _ : Finite (Sym2 V) := Finite.of_surjective (fun p : V × V ↦ s(p.1, p.2))
    (Sym2.ind fun x y ↦ ⟨(x, y), rfl⟩)
  have _ : Finite {s : Finset V // s.card = 2} := Finite.of_equiv _ (offDiagSym2EquivTokenTwo V)
  exact Subtype.finite

private lemma finite_cutComponentPair {V : Type*} [Finite V] (G : SimpleGraph V) :
    Finite (CutComponentPair G) :=
  let _ := finite_twinTwoCuts G
  let _ : ∀ S : twinTwoCuts G, Finite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun _ ↦ finite_connectedComponent _
  Finite.instSigma

private lemma noncommProd_fix_apply {ι W : Type*} {H : SimpleGraph W} {s : Finset ι}
    {f : ι → (H ≃g H)} {comm : (s : Set ι).Pairwise (Commute on f)}
    {P : W} (hfix : ∀ i ∈ s, f i P = P) : (s.noncommProd f comm) P = P :=
  Finset.noncommProd_induction s f comm (fun α : H ≃g H ↦ α P = P)
    (fun α β hα hβ ↦ by simp [RelIso.mul_apply, hβ, hα]) rfl hfix

private noncomputable def zmod2PiHom {ι G : Type*} [Finite ι] [Group G] (f : ι → G)
    (hcomm : ∀ i j, Commute (f i) (f j)) (hsq : ∀ i, f i * f i = 1) :
    Multiplicative (ι → ZMod 2) →* G where
  toFun x :=
    let _ := Fintype.ofFinite ι
    Finset.univ.noncommProd (fun i ↦ if x.toAdd i = 1 then f i else 1) fun i _ j _ _ ↦ by
      dsimp only [Function.onFun]; split_ifs <;> simp [hcomm i j]
  map_one' := by
    let _ := Fintype.ofFinite ι
    exact (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
  map_mul' x y := by
    let _ := Fintype.ofFinite ι
    have hp : ∀ ε : ι → ZMod 2, ((Finset.univ : Finset ι) : Set ι).Pairwise
        (Commute on fun i ↦ if ε i = 1 then f i else 1) := fun ε i _ j _ _ ↦ by
      dsimp only [Function.onFun]; split_ifs <;> simp [hcomm i j]
    have hxy : ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j ↦
        Commute (if y.toAdd i = 1 then f i else 1) (if x.toAdd j = 1 then f j else 1) :=
      fun i _ j _ _ ↦ by dsimp only; split_ifs <;> simp [hcomm i j]
    rw [← Finset.noncommProd_mul_distrib _ _ (hp x.toAdd) (hp y.toAdd) hxy]
    exact Finset.noncommProd_congr rfl (fun i _ ↦ zmod2_add_ite_eq (f i) (hsq i) _ _) _

private lemma zmod2PiHom_apply_noncommProd {ι G : Type*} [Finite ι] [Group G] (f : ι → G)
    (hcomm : ∀ i j, Commute (f i) (f j)) (hsq : ∀ i, f i * f i = 1) (inst : Fintype ι)
    (ε : ι → ZMod 2) (comm : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Commute on fun i ↦ if ε i = 1 then f i else 1)) :
    zmod2PiHom f hcomm hsq (Multiplicative.ofAdd ε) =
      @Finset.noncommProd ι G _ Finset.univ (fun i ↦ if ε i = 1 then f i else 1) comm := by
  dsimp only [zmod2PiHom, MonoidHom.coe_mk, OneHom.coe_mk]
  cases Subsingleton.elim (Fintype.ofFinite ι) inst
  rfl

private lemma zmod2PiHom_apply_single {ι G : Type*} [Finite ι] [Group G] (f : ι → G)
    (hcomm : ∀ i j, Commute (f i) (f j)) (hsq : ∀ i, f i * f i = 1)
    (i : ι) (ε : ι → ZMod 2) (hεi : ε i = 1) (hεne : ∀ j ≠ i, ε j = 0) :
    zmod2PiHom f hcomm hsq (Multiplicative.ofAdd ε) = f i := by
  classical
  let inst := Fintype.ofFinite ι
  let hcomm' : ((Finset.univ : Finset ι) : Set ι).Pairwise
      (Commute on fun j ↦ if ε j = 1 then f j else 1) :=
    fun j _ k _ _ ↦ by dsimp only [Function.onFun]; split_ifs <;> simp [hcomm j k]
  rw [zmod2PiHom_apply_noncommProd f hcomm hsq inst ε hcomm']
  have herase := Finset.mul_noncommProd_erase (s := Finset.univ) (a := i) (Finset.mem_univ i)
    (fun j ↦ if ε j = 1 then f j else 1) hcomm'
  rw [← herase]
  have h1 : (Finset.univ.erase i).noncommProd (fun j ↦ if ε j = 1 then f j else 1)
      (hcomm'.mono (Finset.coe_subset.mpr (Finset.erase_subset i Finset.univ))) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ by
      simp [hεne j (Finset.ne_of_mem_erase hj)]).trans (one_pow _)
  simp [hεi, h1]

end Helpers

section TwinTranspositionSubgroup

variable {V : Type*}

/-- The subgroup `\mathcal T_G \le \Aut(G)` generated by the twin-pair transpositions
`cutSwapIso S` for `S ∈ twinTwoCuts G`. -/
noncomputable def twinTranspositionSubgroup (G : SimpleGraph V) : Subgroup (G ≃g G) :=
  Subgroup.closure (Set.range (cutSwapIso (G := G)))

/-- Definitional characterization of `twinTranspositionSubgroup`. -/
theorem twinTranspositionSubgroup_def (G : SimpleGraph V) :
    twinTranspositionSubgroup G = Subgroup.closure (Set.range (cutSwapIso (G := G))) := by rfl

/-- Every twin-cut transposition `cutSwapIso S` belongs to `twinTranspositionSubgroup G`. -/
@[simp] theorem cutSwapIso_mem_twinTranspositionSubgroup (G : SimpleGraph V)
    (S : twinTwoCuts G) : cutSwapIso S ∈ twinTranspositionSubgroup G :=
  Subgroup.subset_closure ⟨S, rfl⟩

/-- Every twin-cut transposition squares to the identity. -/
@[simp] theorem cutSwapIso_sq_eq_one (G : SimpleGraph V) (S : twinTwoCuts G) :
    cutSwapIso S * cutSwapIso S = 1 := by
  ext v; exact cutSwapIso_involutive S v

/-- Conjugating a twin-cut transposition by `h : G ≃g G` gives the transposition of `h(S)`. -/
theorem cutSwapIso_conj (G : SimpleGraph V) (h : G ≃g G) (S : twinTwoCuts G) :
    h * cutSwapIso S * h⁻¹ = cutSwapIso (mapTwinTwoCut h S) := by
  ext v
  change h (cutSwapIso S (h.symm v)) = cutSwapIso (mapTwinTwoCut h S) v
  rw [cutSwapIso_map_apply h S (h.symm v), h.apply_symm_apply]

/-- The twin transposition subgroup `\mathcal T_G` is normal in `\Aut(G)`. -/
instance twinTranspositionSubgroup_normal (G : SimpleGraph V) :
    (twinTranspositionSubgroup G).Normal where
  conj_mem _ hn g := by
    rw [twinTranspositionSubgroup_def] at hn ⊢
    induction hn using Subgroup.closure_induction with
    | mem _ hx =>
      rcases hx with ⟨S, rfl⟩; rw [cutSwapIso_conj]; exact Subgroup.subset_closure ⟨_, rfl⟩
    | one => simp
    | mul x y _ _ ihx ihy =>
      rw [show g * (x * y) * g⁻¹ = (g * x * g⁻¹) * (g * y * g⁻¹) by
        simp only [mul_assoc, inv_mul_cancel_left]]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx =>
      rw [show g * x⁻¹ * g⁻¹ = (g * x * g⁻¹)⁻¹ by simp only [mul_inv_rev, inv_inv, mul_assoc]]
      exact Subgroup.inv_mem _ ihx

/-- In a connected graph, any two twin-cut transpositions commute. -/
theorem cutSwapIso_commute {G : SimpleGraph V} (hG : G.Connected) (S₁ S₂ : twinTwoCuts G) :
    Commute (cutSwapIso S₁) (cutSwapIso S₂) := by
  by_cases hne : S₁ = S₂
  · subst hne; rfl
  · have hdisj := disjoint_of_isTwinTwoCut_ne hG hne
    ext v; simp only [RelIso.mul_apply]
    by_cases hv1 : v ∈ S₁.1.1
    · have hsw1 := Finset.disjoint_left.mp hdisj ((IsTwinTwoCut.mem_cut_swap_equiv S₁ v).mpr hv1)
      rw [cutSwapIso_apply_of_notMem S₂ (Finset.disjoint_left.mp hdisj hv1),
        cutSwapIso_apply_of_notMem S₂ hsw1]
    · by_cases hv2 : v ∈ S₂.1.1
      · have hsw2 := Finset.disjoint_right.mp hdisj ((IsTwinTwoCut.mem_cut_swap_equiv S₂ v).mpr hv2)
        rw [cutSwapIso_apply_of_notMem S₁ hv1, cutSwapIso_apply_of_notMem S₁ hsw2]
      · simp [cutSwapIso_apply_of_notMem S₁ hv1, cutSwapIso_apply_of_notMem S₂ hv2]

private lemma cutSwapIso_apply_left {G : SimpleGraph V} (S : twinTwoCuts G) {a b : V}
    (hab : a ≠ b) (hS : S.1 = tokenPair hab) : cutSwapIso S a = b := by
  classical
  have _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    (isTwinTwoCut_of_mem S).nontrivial.to_nonempty
  obtain ⟨⟨x, hxS⟩, _⟩ :=
    (Classical.arbitrary (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent).exists_rep
  have haS : a ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl)
  have hax : a ≠ x := fun h ↦ hxS (h ▸ haS)
  have hbx : b ≠ x := fun h ↦ hxS (h ▸ hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl))
  let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩
  have h1 : componentSwitch G S C (tokenPair hax) = (cutSwapIso S).twoToken (tokenPair hax) := by
    rw [componentSwitch_apply_def]
    exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨a, x, hax, haS, hxS, rfl, rfl⟩).elim
  have h2 := componentSwitch_apply_tokenPair_mem hab hS hxS rfl hax hbx
  have h3 := tokenGraph_two_apply_tokenPair (cutSwapIso S) hax
  rw [← h1, h2, tokenPair_eq_iff] at h3
  rw [cutSwapIso_apply_of_notMem S hxS] at h3
  rcases h3 with ⟨rfl, _⟩ | ⟨hbx', _⟩
  · rfl
  · exact (hbx hbx').elim

private lemma cutSwapIso_apply_right {G : SimpleGraph V} (S : twinTwoCuts G) {a b : V}
    (hab : a ≠ b) (hS : S.1 = tokenPair hab) : cutSwapIso S b = a :=
  cutSwapIso_apply_left S hab.symm (hS.trans (tokenPair_comm hab))

private lemma cutSwapIso_twoToken_self {G : SimpleGraph V} (S : twinTwoCuts G) :
    (cutSwapIso S).twoToken S.1 = S.1 := by
  obtain ⟨a, b, hab, hS, _⟩ := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
  rw [hS, tokenGraph_two_apply_tokenPair]
  apply Subtype.ext; ext w
  simp [mem_tokenPair_iff, cutSwapIso_apply_left S hab hS, cutSwapIso_apply_right S hab hS,
    or_comm]

private lemma mapTwinTwoCut_cutSwapIso {G : SimpleGraph V} (hG : G.Connected)
    (R S : twinTwoCuts G) : mapTwinTwoCut (cutSwapIso R) S = S := by
  apply Subtype.ext; rw [mapTwinTwoCut_apply_val]
  by_cases hRS : R = S
  · subst hRS; exact cutSwapIso_twoToken_self R
  · have hdisj := disjoint_of_isTwinTwoCut_ne hG hRS
    obtain ⟨a, b, hab, hS, _⟩ := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
    have haR : a ∉ R.1.1 := Finset.disjoint_right.mp hdisj
      (hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl))
    have hbR : b ∉ R.1.1 := Finset.disjoint_right.mp hdisj
      (hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl))
    rw [hS, tokenGraph_two_apply_tokenPair]
    apply Subtype.ext; ext w
    simp [mem_tokenPair_iff, cutSwapIso_apply_of_notMem R haR, cutSwapIso_apply_of_notMem R hbR]

/-- Elements of `twinTranspositionSubgroup G` stabilize every twin `2`-cut setwise. -/
theorem mapTwinTwoCut_of_mem_twinTranspositionSubgroup {G : SimpleGraph V} (hG : G.Connected)
    {g : G ≃g G} (hg : g ∈ twinTranspositionSubgroup G) (S : twinTwoCuts G) :
    mapTwinTwoCut g S = S := by
  rw [twinTranspositionSubgroup_def] at hg
  induction hg using Subgroup.closure_induction with
  | mem _ hx => rcases hx with ⟨R, rfl⟩; exact mapTwinTwoCut_cutSwapIso hG R S
  | one => change mapTwinTwoCut (Iso.refl : G ≃g G) S = S; simp
  | mul α β _ _ ihα ihβ =>
    have hmul : α * β = β.trans α := rfl
    rw [hmul, mapTwinTwoCut_trans, Equiv.trans_apply, ihβ, ihα]
  | inv α _ ihα =>
    have hinv : α⁻¹ = α.symm := rfl
    rw [hinv, ← mapTwinTwoCut_symm]
    exact (mapTwinTwoCut α).symm_apply_eq.mpr ihα.symm

/-- Explicit homomorphism from `Multiplicative (twinTwoCuts G → ZMod 2)` onto
`twinTranspositionSubgroup G`. -/
noncomputable def twinTranspositionHom (G : SimpleGraph V) [Finite V] (hG : G.Connected) :
    Multiplicative (twinTwoCuts G → ZMod 2) →* (G ≃g G) :=
  let _ := finite_twinTwoCuts G
  zmod2PiHom (cutSwapIso (G := G)) (cutSwapIso_commute hG) (cutSwapIso_sq_eq_one G)

/-- Every element in the image of `twinTranspositionHom G hG` lies in
`twinTranspositionSubgroup G`. -/
theorem twinTranspositionHom_mem {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (x : Multiplicative (twinTwoCuts G → ZMod 2)) :
    twinTranspositionHom G hG x ∈ twinTranspositionSubgroup G := by
  let _ := finite_twinTwoCuts G
  let inst := Fintype.ofFinite (twinTwoCuts G)
  change twinTranspositionHom G hG (Multiplicative.ofAdd x.toAdd) ∈ twinTranspositionSubgroup G
  dsimp only [twinTranspositionHom]
  rw [zmod2PiHom_apply_noncommProd _ _ _ inst x.toAdd
    (fun S _ R _ _ ↦ by dsimp only [Function.onFun]; split_ifs <;> simp [cutSwapIso_commute hG])]
  refine Finset.noncommProd_induction _ _ _ (· ∈ twinTranspositionSubgroup G)
    (fun _ _ ha hb ↦ Subgroup.mul_mem _ ha hb) (Subgroup.one_mem _) fun S _ ↦ ?_
  split_ifs
  · exact cutSwapIso_mem_twinTranspositionSubgroup G S
  · exact Subgroup.one_mem _

/-- Action of `twinTranspositionHom G hG` on a vertex inside a twin `2`-cut `S`. -/
theorem twinTranspositionHom_apply_cut {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (ε : twinTwoCuts G → ZMod 2) (S : twinTwoCuts G) {a b : V} (hab : a ≠ b)
    (hS : S.1 = tokenPair hab) :
    twinTranspositionHom G hG (Multiplicative.ofAdd ε) a = if ε S = 1 then b else a := by
  classical
  let _ := finite_twinTwoCuts G
  let inst := Fintype.ofFinite (twinTwoCuts G)
  let hcomm' : ((Finset.univ : Finset (twinTwoCuts G)) : Set (twinTwoCuts G)).Pairwise
      (Commute on fun R ↦ if ε R = 1 then cutSwapIso R else 1) :=
    fun R₁ _ R₂ _ _ ↦ by dsimp only [Function.onFun]; split_ifs <;> simp [cutSwapIso_commute hG]
  dsimp only [twinTranspositionHom]
  rw [zmod2PiHom_apply_noncommProd _ _ _ inst ε hcomm']
  have herase := Finset.mul_noncommProd_erase (s := Finset.univ) (a := S) (Finset.mem_univ S)
    (fun R ↦ if ε R = 1 then cutSwapIso R else 1) hcomm'
  rw [← herase]
  have haS : a ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl)
  have hfix : ((Finset.univ.erase S).noncommProd (fun R ↦ if ε R = 1 then cutSwapIso R else 1)
      (hcomm'.mono (Finset.coe_subset.mpr (Finset.erase_subset S Finset.univ)))) a = a :=
    noncommProd_fix_apply fun R hR ↦ by
      have haR := notMem_of_ne_twinTwoCuts hG (Finset.ne_of_mem_erase hR) haS
      split_ifs
      · exact cutSwapIso_apply_of_notMem R haR
      · rfl
  simp only [RelIso.mul_apply, hfix]
  split_ifs
  · exact cutSwapIso_apply_left S hab hS
  · rfl

/-- In a finite connected graph, `twinTranspositionHom G hG` is injective. -/
theorem twinTranspositionHom_injective {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    Function.Injective (twinTranspositionHom G hG) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine Multiplicative.ext (funext fun S ↦ ?_)
  obtain ⟨a, b, hab, hS, _⟩ := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
  have ha := twinTranspositionHom_apply_cut hG x.toAdd S hab hS
  change (twinTranspositionHom G hG x) a = _ at ha
  rw [hx] at ha
  change a = if x.toAdd S = 1 then b else a at ha
  rcases zmod2_eq_zero_or_one (x.toAdd S) with h0 | h1
  · exact h0
  · exfalso; rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1).elim)] at ha; exact hab ha

/-- The range of `twinTranspositionHom G hG` is `twinTranspositionSubgroup G`. -/
theorem twinTranspositionHom_range {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    (twinTranspositionHom G hG).range = twinTranspositionSubgroup G := by
  refine le_antisymm (fun _ ⟨x, hx⟩ ↦ hx ▸ twinTranspositionHom_mem hG x) ?_
  rw [twinTranspositionSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨S, rfl⟩
  let _ := finite_twinTwoCuts G
  let _ := Classical.propDecidable
  refine ⟨Multiplicative.ofAdd (fun R ↦ if R = S then 1 else 0), ?_⟩
  exact zmod2PiHom_apply_single (cutSwapIso (G := G)) (cutSwapIso_commute hG)
    (cutSwapIso_sq_eq_one G) S _ (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)
    (fun R hRS ↦ ite_eq_right_iff.mpr fun h ↦ (hRS h).elim)

/-- Cardinality of `\mathcal T_G`: `|\mathcal T_G| = 2^{|\mathcal Q_2(G)|}`. -/
theorem natCard_twinTranspositionSubgroup {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    Nat.card (twinTranspositionSubgroup G) = 2 ^ Nat.card (twinTwoCuts G) := by
  let _ := finite_twinTwoCuts G
  let _ := Fintype.ofFinite (twinTwoCuts G)
  let _ := Classical.decEq (twinTwoCuts G)
  let e : Multiplicative (twinTwoCuts G → ZMod 2) ≃* twinTranspositionSubgroup G :=
    MulEquiv.ofBijective
      ((twinTranspositionHom G hG).codRestrict (twinTranspositionSubgroup G)
        (twinTranspositionHom_mem hG))
      ⟨fun x y h ↦ twinTranspositionHom_injective hG (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        rw [← twinTranspositionHom_range hG] at hy; obtain ⟨x, rfl⟩ := hy; exact ⟨x, rfl⟩⟩
  calc Nat.card (twinTranspositionSubgroup G)
      = Nat.card (Multiplicative (twinTwoCuts G → ZMod 2)) := (Nat.card_congr e.toEquiv).symm
    _ = Nat.card (twinTwoCuts G → ZMod 2) := Nat.card_congr Multiplicative.toAdd
    _ = Fintype.card (twinTwoCuts G → ZMod 2) := Nat.card_eq_fintype_card
    _ = 2 ^ Fintype.card (twinTwoCuts G) := by simp
    _ = 2 ^ Nat.card (twinTwoCuts G) := by rw [Nat.card_eq_fintype_card]

end TwinTranspositionSubgroup

/-! ### 2. Switch Module and Switch Subgroup -/

section SwitchModule

variable {V : Type*}

/-- Homomorphism `\tau : \mathbb F_2^{I_G} \to \Aut(F_2(G))` sending `\varepsilon` to
`\prod_{(S, C) \in I_G} \tau_{S, C}^{\varepsilon_{S, C}}`. -/
noncomputable def switchHom (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    Multiplicative (CutComponentPair G → ZMod 2) →* (G.twoTokenGraph ≃g G.twoTokenGraph) :=
  let _ := finite_cutComponentPair G
  zmod2PiHom (fun p : CutComponentPair G ↦ componentSwitch G p.1 p.2)
    (fun p₁ p₂ ↦ componentSwitch_commute hG hcard p₁.1 p₂.1 p₁.2 p₂.2)
    (fun p ↦ componentSwitch_sq_eq_one G p.1 p.2)

/-- Product formula for `switchHom`. -/
theorem switchHom_apply_noncommProd (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (inst : Fintype (CutComponentPair G))
    (ε : CutComponentPair G → ZMod 2)
    (comm : ((Finset.univ : Finset (CutComponentPair G)) : Set (CutComponentPair G)).Pairwise
      (Commute on fun p ↦ if ε p = 1 then componentSwitch G p.1 p.2 else 1)) :
    switchHom G hG hcard (Multiplicative.ofAdd ε) =
      @Finset.noncommProd (CutComponentPair G) (G.twoTokenGraph ≃g G.twoTokenGraph) _
        Finset.univ (fun p ↦ if ε p = 1 then componentSwitch G p.1 p.2 else 1) comm := by
  let _ := finite_cutComponentPair G
  exact zmod2PiHom_apply_noncommProd
    (fun p : CutComponentPair G ↦ componentSwitch G p.1 p.2)
    (fun p₁ p₂ ↦ componentSwitch_commute hG hcard p₁.1 p₂.1 p₁.2 p₂.2)
    (fun p ↦ componentSwitch_sq_eq_one G p.1 p.2) inst ε comm

/-- Evaluation of `switchHom` on a coordinate basis vector. -/
theorem switchHom_single (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) [DecidableEq (CutComponentPair G)] (p : CutComponentPair G) :
    switchHom G hG hcard (Multiplicative.ofAdd (Pi.single p 1)) = componentSwitch G p.1 p.2 := by
  let _ := finite_cutComponentPair G
  exact zmod2PiHom_apply_single (fun q : CutComponentPair G ↦ componentSwitch G q.1 q.2)
    (fun p₁ p₂ ↦ componentSwitch_commute hG hcard p₁.1 p₂.1 p₁.2 p₂.2)
    (fun q ↦ componentSwitch_sq_eq_one G q.1 q.2)
    p (Pi.single p 1) (Pi.single_eq_same p 1) (fun q hqp ↦ Pi.single_eq_of_ne hqp 1)

private def InvarPair {V : Type*} (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) (a : V)
    (P : {s : Finset V // s.card = 2}) : Prop :=
  ∃ (y : V) (hyS : y ∉ S.1.1),
    (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨y, hyS⟩ = C ∧
      ∃ hay : a ≠ y, P = tokenPair hay

private lemma cutSwapIso_ne_of_mem {G : SimpleGraph V} (R : twinTwoCuts G) {y : V}
    (hyR : y ∈ R.1.1) : y ≠ cutSwapIso R y := by
  obtain ⟨c, d, hcd, hR, _⟩ := (isTwinTwoCut_of_mem R).exists_tokenPair_eq
  rw [hR, mem_tokenPair_iff] at hyR
  rcases hyR with rfl | rfl
  · rw [cutSwapIso_apply_left R hcd hR]; exact hcd
  · rw [cutSwapIso_apply_right R hcd hR]; exact hcd.symm

private lemma componentSwitch_preserves_invarPair {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) {S R : twinTwoCuts G} (hRS : R ≠ S)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent)
    (D : (G.induce (R.1.1 : Set V)ᶜ).ConnectedComponent)
    {a : V} (haS : a ∈ S.1.1) {P : {s : Finset V // s.card = 2}}
    (hP : InvarPair G S C a P) :
    InvarPair G S C a (componentSwitch G R D P) := by
  obtain ⟨y, hyS, hyC, hay, rfl⟩ := hP
  have haR := notMem_of_ne_twinTwoCuts hG hRS haS
  by_cases hyR : y ∈ R.1.1
  · let y' := cutSwapIso R y
    have hy'R : y' ∈ R.1.1 := (IsTwinTwoCut.mem_cut_swap_equiv R y).mpr hyR
    have hy'S : y' ∉ S.1.1 := notMem_of_ne_twinTwoCuts hG hRS.symm hy'R
    have hyy' : y ≠ y' := cutSwapIso_ne_of_mem R hyR
    have hR_eq : R.1 = tokenPair hyy' := ((isTwinTwoCut_of_mem R).isTwins_of_mem hyR hy'R hyy').1
    have hay' : a ≠ y' := fun h ↦ haR (h ▸ hy'R)
    have hsame : (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨y', hy'S⟩ = C :=
      (same_component_of_ne_of_five_le_card hG hcard hRS.symm hyy' hR_eq hyS hy'S).symm.trans hyC
    by_cases haD : (G.induce (R.1.1 : Set V)ᶜ).connectedComponentMk ⟨a, haR⟩ = D
    · refine ⟨y', hy'S, hsame, hay', ?_⟩
      rw [tokenPair_comm hay,
        componentSwitch_apply_tokenPair_mem hyy' hR_eq haR haD hay.symm hay'.symm,
        tokenPair_comm hay'.symm]
    · rw [componentSwitch_apply_of_mem_not_component R D
        ((mem_tokenPair_iff hay).mpr (.inl rfl)) haR haD]
      exact ⟨y, hyS, hyC, hay, rfl⟩
  · have hdisj : Disjoint (tokenPair hay).1 R.1.1 := Finset.disjoint_left.mpr fun z hz ↦ by
      rw [mem_tokenPair_iff] at hz; rcases hz with rfl | rfl <;> assumption
    rw [componentSwitch_apply_of_disjoint R D hdisj]
    exact ⟨y, hyS, hyC, hay, rfl⟩

private lemma b_mem_switchHom_tokenPair_iff {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (ε : CutComponentPair G → ZMod 2)
    {S : twinTwoCuts G} {a b x : V} (hab : a ≠ b) (hS : S.1 = tokenPair hab)
    (hxS : x ∉ S.1.1) (hax : a ≠ x) :
    let C := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x, hxS⟩
    b ∈ (switchHom G hG hcard (Multiplicative.ofAdd ε) (tokenPair hax)).1 ↔ ε ⟨S, C⟩ = 1 := by
  classical
  intro C
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun q ↦ if ε q = 1 then componentSwitch G q.1 q.2 else 1
  have hcomm_set : ∀ s : Finset (CutComponentPair G),
      (s : Set (CutComponentPair G)).Pairwise (Commute on f) :=
    fun _ q₁ _ q₂ _ _ ↦ by
      dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hcard]
  rw [switchHom_apply_noncommProd G hG hcard inst ε (hcomm_set _)]
  let p₀ : CutComponentPair G := ⟨S, C⟩
  let s_same := Finset.univ.filter (fun q : CutComponentPair G ↦ q.1 = S ∧ q ≠ p₀)
  let s_other := Finset.univ.filter (fun q : CutComponentPair G ↦ q.1 ≠ S)
  have hdisj_so : Disjoint s_same s_other := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1.1
  have hp₀_not : p₀ ∉ s_same ∪ s_other := by simp [s_same, s_other, p₀]
  have huniv : Finset.univ = insert p₀ (s_same ∪ s_other) := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_and, true_iff, s_same, s_other]
    by_cases hq1 : q.1 = S
    · exact (em (q = p₀)).imp_right (fun h ↦ .inl ⟨hq1, h⟩)
    · exact .inr (.inr hq1)
  have h1 := Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) (hcomm_set _)
  have h2 := Finset.noncommProd_insert_of_notMem (s_same ∪ s_other) p₀ f (hcomm_set _) hp₀_not
  have h3 := Finset.noncommProd_union_of_disjoint hdisj_so f (hcomm_set _)
  rw [h1, h2, h3]
  have haS : a ∈ S.1.1 := hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl)
  have hQ₁ : InvarPair G S C a ((s_other.noncommProd f (hcomm_set _)) (tokenPair hax)) := by
    refine Finset.noncommProd_induction s_other f _
      (p := fun α : G.twoTokenGraph ≃g G.twoTokenGraph ↦
        ∀ P, InvarPair G S C a P → InvarPair G S C a (α P))
      (fun α β hα hβ P hP ↦ hα (β P) (hβ P hP)) (fun _ hP ↦ hP) (fun q hq P hP ↦ ?_)
      (tokenPair hax) ⟨x, hxS, rfl, hax, rfl⟩
    dsimp [f]; split_ifs
    · exact componentSwitch_preserves_invarPair hG hcard (Finset.mem_filter.mp hq).2 C q.2 haS hP
    · exact hP
  obtain ⟨y, hyS, hyC, hay, hQ₁_eq⟩ := hQ₁
  have hQ₂ : (s_same.noncommProd f (hcomm_set _))
      ((s_other.noncommProd f (hcomm_set _)) (tokenPair hax)) = tokenPair hay := by
    rw [hQ₁_eq]
    refine noncommProd_fix_apply fun ⟨R, D⟩ hq ↦ ?_
    obtain ⟨hq1, hqp⟩ := (Finset.mem_filter.mp hq).2
    dsimp at hq1; subst hq1
    have hDC : D ≠ C := fun h ↦ hqp (by subst h; rfl)
    dsimp [f]; split_ifs
    · exact componentSwitch_apply_of_mem_not_component R D
        ((mem_tokenPair_iff hay).mpr (.inr rfl)) hyS (hyC.symm ▸ hDC.symm)
    · rfl
  simp only [RelIso.mul_apply]; rw [hQ₂]; dsimp [f, p₀]
  have hby : b ≠ y := fun h ↦ hyS (h ▸ (hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl)))
  by_cases hε : ε ⟨S, C⟩ = 1
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hε).elim,
      componentSwitch_apply_tokenPair_mem hab hS hyS hyC hay hby, mem_tokenPair_iff]
    simp [hε]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hε h).elim, RelIso.coe_one, id_eq, mem_tokenPair_iff]
    simp [hab.symm, hby, hε]

/-- Injectivity of `\tau : \mathbb F_2^{I_G} \to \Aut(F_2(G))`. -/
theorem switchHom_injective {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) : Function.Injective (switchHom G hG hcard) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  refine Multiplicative.ext (funext fun ⟨S, C⟩ ↦ ?_)
  obtain ⟨a, b, hab, hS, _⟩ := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
  obtain ⟨⟨x₀, hxS⟩, hxC⟩ := C.exists_rep
  have hax : a ≠ x₀ := fun h ↦ hxS (h ▸ hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl))
  have hb_not : b ∉ (tokenPair hax).1 := by
    rw [mem_tokenPair_iff]; rintro (rfl | rfl)
    · exact hab rfl
    · exact hxS (hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl))
  have hiff := b_mem_switchHom_tokenPair_iff hG hcard x.toAdd hab hS hxS hax
  change b ∈ (switchHom G hG hcard x (tokenPair hax)).1 ↔ _ at hiff
  change (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x₀, hxS⟩ = C at hxC
  rw [hxC, hx] at hiff
  simp only [RelIso.coe_one, id_eq, hb_not, false_iff] at hiff
  exact (zmod2_eq_zero_or_one (x.toAdd ⟨S, C⟩)).resolve_right hiff

/-- The switch subgroup `\mathcal S_G = \tau(\mathbb F_2^{I_G}) \le \Aut(F_2(G))`. -/
noncomputable def switchSubgroup (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) : Subgroup (G.twoTokenGraph ≃g G.twoTokenGraph) :=
  (switchHom G hG hcard).range

/-- Definitional characterization of `switchSubgroup`. -/
theorem switchSubgroup_def (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    switchSubgroup G hG hcard = (switchHom G hG hcard).range := by rfl

/-- Membership characterization for `switchSubgroup`. -/
@[simp] theorem mem_switchSubgroup_iff (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (α : G.twoTokenGraph ≃g G.twoTokenGraph) :
    α ∈ switchSubgroup G hG hcard ↔ ∃ x, switchHom G hG hcard x = α := by rfl

/-- Block indicator vector `\mathbf 1_S \in \mathbb F_2^{I_G}` supported on cut `S`. -/
noncomputable def switchBlockVec (G : SimpleGraph V) (S : twinTwoCuts G) :
    CutComponentPair G → ZMod 2 :=
  let _ := Classical.propDecidable
  fun p ↦ if p.1 = S then 1 else 0

/-- Definitional characterization of `switchBlockVec`. -/
theorem switchBlockVec_def (G : SimpleGraph V) (S : twinTwoCuts G) :
    switchBlockVec G S =
      (let _ := Classical.propDecidable; fun p ↦ if p.1 = S then 1 else 0) := by rfl

/-- Evaluation of `switchBlockVec G S` on `(S, C)`. -/
@[simp] theorem switchBlockVec_apply_self (G : SimpleGraph V) (S : twinTwoCuts G)
    (C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
    switchBlockVec G S ⟨S, C⟩ = 1 := by
  dsimp only [switchBlockVec]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- Evaluation of `switchBlockVec G S` on a pair with first coordinate `S`. -/
theorem switchBlockVec_apply_of_eq {G : SimpleGraph V} {S : twinTwoCuts G}
    {p : CutComponentPair G} (h : p.1 = S) : switchBlockVec G S p = 1 := by
  rcases p with ⟨R, C⟩; dsimp at h; subst h; exact switchBlockVec_apply_self G R C

/-- Evaluation of `switchBlockVec G S` on a pair with first coordinate different from `S`. -/
theorem switchBlockVec_apply_of_ne {G : SimpleGraph V} {S : twinTwoCuts G}
    {p : CutComponentPair G} (h : p.1 ≠ S) : switchBlockVec G S p = 0 := by
  dsimp only [switchBlockVec]
  split_ifs with h'
  · exact (h h').elim
  · rfl

/-- The block-constant subspace `\bigoplus_{S \in \mathcal Q_2(G)} \langle \mathbf 1_S \rangle`
inside `\mathbb F_2^{I_G}`. -/
noncomputable def switchBlockSpan (G : SimpleGraph V) :
    Submodule (ZMod 2) (CutComponentPair G → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (switchBlockVec G))

/-- Definitional characterization of `switchBlockSpan`. -/
theorem switchBlockSpan_def (G : SimpleGraph V) :
    switchBlockSpan G = Submodule.span (ZMod 2) (Set.range (switchBlockVec G)) := by rfl

/-- Each block indicator `switchBlockVec G S` lies in `switchBlockSpan G`. -/
@[simp] theorem switchBlockVec_mem_switchBlockSpan (G : SimpleGraph V) (S : twinTwoCuts G) :
    switchBlockVec G S ∈ switchBlockSpan G :=
  Submodule.subset_span ⟨S, rfl⟩

/-- A vector `\varepsilon : I_G \to \mathbb F_2` belongs to `switchBlockSpan G` iff it is
constant on the components of `G - S` for each twin `2`-cut `S`. -/
theorem mem_switchBlockSpan_iff {G : SimpleGraph V} [Finite V]
    (ε : CutComponentPair G → ZMod 2) :
    ε ∈ switchBlockSpan G ↔
      ∀ (S : twinTwoCuts G) (C₁ C₂ : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent),
        ε ⟨S, C₁⟩ = ε ⟨S, C₂⟩ := by
  constructor
  · intro hε
    rw [switchBlockSpan_def] at hε
    induction hε using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨R, rfl⟩
      intro S C₁ C₂
      by_cases hSR : S = R
      · subst hSR; simp
      · rw [switchBlockVec_apply_of_ne (p := ⟨S, C₁⟩) hSR,
          switchBlockVec_apply_of_ne (p := ⟨S, C₂⟩) hSR]
    | zero => intro _ _ _; rfl
    | add _ _ _ _ ihx ihy => intro S C₁ C₂; simp [ihx S C₁ C₂, ihy S C₁ C₂]
    | smul _ _ _ ihx => intro S C₁ C₂; simp [ihx S C₁ C₂]
  · intro hconst
    let _ := finite_twinTwoCuts G
    let _ := Fintype.ofFinite (twinTwoCuts G)
    have hrep : ε = ∑ S : twinTwoCuts G,
        let _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
          (isTwinTwoCut_of_mem S).nontrivial.to_nonempty
        ε ⟨S, Classical.arbitrary _⟩ • switchBlockVec G S := by
      ext ⟨R, C⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single R]
      · simp only [switchBlockVec_apply_self, mul_one]; exact hconst R C _
      · intro S _ hSR; rw [switchBlockVec_apply_of_ne (p := ⟨R, C⟩) hSR.symm, mul_zero]
      · intro hR; exact (hR (Finset.mem_univ R)).elim
    rw [hrep]
    exact Submodule.sum_mem _ fun S _ ↦
      Submodule.smul_mem _ _ (switchBlockVec_mem_switchBlockSpan G S)

private lemma prod_componentSwitch_tokenPair_half {G : SimpleGraph V}
    (S : twinTwoCuts G) [Fintype (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent]
    {u v : V} (huv : u ≠ v) (hu : u ∈ S.1.1) (hv : v ∉ S.1.1)
    (comm : ((Finset.univ : Finset (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) :
      Set (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent).Pairwise
        (Commute on fun C ↦ componentSwitch G S C)) :
    (Finset.univ.noncommProd (fun C ↦ componentSwitch G S C) comm) (tokenPair huv) =
      (cutSwapIso S).twoToken (tokenPair huv) := by
  classical
  let C₀ := (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨v, hv⟩
  rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ C₀)]
  have hfix : ((Finset.univ.erase C₀).noncommProd (fun C ↦ componentSwitch G S C)
      (comm.mono (Finset.coe_subset.mpr (Finset.erase_subset C₀ Finset.univ)))) (tokenPair huv) =
      tokenPair huv :=
    noncommProd_fix_apply fun C hC ↦ componentSwitch_apply_of_mem_not_component S C
      ((mem_tokenPair_iff huv).mpr (.inr rfl)) hv (Finset.ne_of_mem_erase hC).symm
  simp only [RelIso.mul_apply, hfix]
  rw [componentSwitch_apply_def]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨u, v, huv, hu, hv, rfl, rfl⟩).elim

/-- `\tau_{\mathbf 1_S} = s_S^{(2)}`. -/
theorem switchHom_blockVec (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (S : twinTwoCuts G) :
    switchHom G hG hcard (Multiplicative.ofAdd (switchBlockVec G S)) = (cutSwapIso S).twoToken := by
  classical
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let _ := finite_connectedComponent (G.induce (S.1.1 : Set V)ᶜ)
  let _ := Fintype.ofFinite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent
  let f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph) :=
    fun p ↦ if switchBlockVec G S p = 1 then componentSwitch G p.1 p.2 else 1
  have hcomm_set : ∀ s : Finset (CutComponentPair G),
      (s : Set (CutComponentPair G)).Pairwise (Commute on f) :=
    fun _ p _ q _ _ ↦ by
      dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hcard]
  rw [switchHom_apply_noncommProd G hG hcard inst (switchBlockVec G S) (hcomm_set _)]
  let sS := Finset.univ.filter (fun p : CutComponentPair G ↦ p.1 = S)
  let sN := Finset.univ.filter (fun p : CutComponentPair G ↦ p.1 ≠ S)
  have hdisj : Disjoint sS sN := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have huniv : Finset.univ = sS ∪ sN := by ext p; simp [sS, sN, eq_or_ne p.1 S]
  have hN : sN.noncommProd f (hcomm_set _) = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun p hp ↦ by
      dsimp [f]; simp [switchBlockVec_apply_of_ne (Finset.mem_filter.mp hp).2]).trans (one_pow _)
  have hsS_eq : sS = (Finset.univ : Finset (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent).map
      ⟨fun C ↦ (⟨S, C⟩ : CutComponentPair G),
        fun _ _ h ↦ by injection h⟩ := by
    ext ⟨R, C⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, sS]
    exact ⟨fun hR ↦ by subst hR; exact ⟨C, rfl⟩, fun ⟨_, h⟩ ↦ congrArg Sigma.fst h.symm⟩
  have hprodS : sS.noncommProd f (hcomm_set _) =
      Finset.univ.noncommProd (fun C ↦ componentSwitch G S C)
        (fun C₁ _ C₂ _ _ ↦ componentSwitch_commute_of_eq G S C₁ C₂) := by
    refine (Finset.noncommProd_congr hsS_eq (fun _ _ ↦ rfl) (hcomm_set _)).trans ?_
    refine (noncommProd_map Finset.univ
      ⟨fun C ↦ (⟨S, C⟩ : CutComponentPair G), fun _ _ h ↦ by injection h⟩
      f (fun p _ q _ _ ↦ by
        dsimp [Function.onFun, f]; split_ifs <;> simp [componentSwitch_commute hG hcard])
      (fun C₁ _ C₂ _ _ ↦ by
        dsimp [Function.onFun, Function.comp_def, f]
        split_ifs <;> simp [componentSwitch_commute hG hcard])).trans ?_
    exact Finset.noncommProd_congr rfl (fun C _ ↦ by
      dsimp [Function.comp_def, f]
      split_ifs with h
      · rfl
      · exact (h (switchBlockVec_apply_self G S C)).elim) _
  have h1 := Finset.noncommProd_congr huniv (fun _ _ ↦ rfl) (hcomm_set _)
  have h2 := Finset.noncommProd_union_of_disjoint hdisj f (hcomm_set _)
  rw [h1, h2, hN, mul_one, hprodS]
  refine RelIso.ext fun P ↦ ?_
  obtain ⟨u, v, huv, rfl⟩ := exists_tokenPair_eq P
  by_cases hu : u ∈ S.1.1
  · by_cases hv : v ∈ S.1.1
    · have hPS : tokenPair huv = S.1 := ((isTwinTwoCut_of_mem S).isTwins_of_mem hu hv huv).1.symm
      rw [hPS, cutSwapIso_twoToken_self S]
      exact noncommProd_fix_apply fun C _ ↦ componentSwitch_apply_self G S C
    · exact prod_componentSwitch_tokenPair_half S huv hu hv _
  · by_cases hv : v ∈ S.1.1
    · rw [tokenPair_comm huv]; exact prod_componentSwitch_tokenPair_half S huv.symm hv hu _
    · have hdisjP : Disjoint (tokenPair huv).1 S.1.1 := Finset.disjoint_left.mpr fun z hz ↦ by
        rw [mem_tokenPair_iff] at hz; rcases hz with rfl | rfl <;> assumption
      have hfix : (Finset.univ.noncommProd (fun C ↦ componentSwitch G S C)
          (fun C₁ _ C₂ _ _ ↦ componentSwitch_commute_of_eq G S C₁ C₂)) (tokenPair huv) =
          tokenPair huv :=
        noncommProd_fix_apply fun C _ ↦ componentSwitch_apply_of_disjoint S C hdisjP
      rw [hfix, tokenGraph_two_apply_tokenPair]
      simp [cutSwapIso_apply_of_notMem S hu, cutSwapIso_apply_of_notMem S hv]

/-- Image of the block-constant subspace under `\tau` equals `\mathcal T_G^{(2)}`. -/
theorem switchHom_map_blockSpan (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    ((switchBlockSpan G).toAddSubgroup.toSubgroup).map (switchHom G hG hcard) =
      (twinTranspositionSubgroup G).map (twoTokenAutHom G) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    suffices h : ∀ ε ∈ switchBlockSpan G,
        switchHom G hG hcard (Multiplicative.ofAdd ε) ∈
          (twinTranspositionSubgroup G).map (twoTokenAutHom G) from h x.toAdd hx
    intro ε hε
    rw [switchBlockSpan_def] at hε
    induction hε using Submodule.span_induction with
    | mem _ hy =>
      rcases hy with ⟨S, rfl⟩
      rw [switchHom_blockVec]
      exact ⟨cutSwapIso S, cutSwapIso_mem_twinTranspositionSubgroup G S, rfl⟩
    | zero => simp
    | add _ _ _ _ ihy ihz => rw [ofAdd_add, map_mul]; exact Subgroup.mul_mem _ ihy ihz
    | smul c _ _ ihy => rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp [ihy]
  · rw [Subgroup.map_le_iff_le_comap, twinTranspositionSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨S, rfl⟩
    simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_map]
    exact ⟨Multiplicative.ofAdd (switchBlockVec G S), switchBlockVec_mem_switchBlockSpan G S,
      switchHom_blockVec G hG hcard S⟩

/-- Intersection identity `\mathcal S_G \cap \Aut(G)^{(2)} = \mathcal T_G^{(2)}`. -/
theorem switchSubgroup_inf_induced (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    switchSubgroup G hG hcard ⊓ (twoTokenAutHom G).range =
      (twinTranspositionSubgroup G).map (twoTokenAutHom G) := by
  refine le_antisymm ?_ (le_inf ?_ fun _ ⟨t, _, ht⟩ ↦ ⟨t, ht⟩)
  · rintro α ⟨⟨x, hx⟩, ⟨h, hh⟩⟩
    rw [← switchHom_map_blockSpan G hG hcard, Subgroup.mem_map]
    refine ⟨x, ?_, hx⟩
    change x.toAdd ∈ switchBlockSpan G
    rw [mem_switchBlockSpan_iff]
    intro S C₁ C₂
    have hfix_S : switchHom G hG hcard x S.1 = S.1 := by
      let _ := finite_cutComponentPair G
      let inst := Fintype.ofFinite (CutComponentPair G)
      change switchHom G hG hcard (Multiplicative.ofAdd x.toAdd) S.1 = S.1
      rw [switchHom_apply_noncommProd G hG hcard inst x.toAdd (fun p _ q _ _ ↦ by
        dsimp only [Function.onFun]; split_ifs <;> simp [componentSwitch_commute hG hcard])]
      refine noncommProd_fix_apply fun p _ ↦ ?_
      split_ifs
      · rcases p with ⟨R, C⟩; dsimp only at *
        by_cases hRS : R = S
        · subst hRS; exact componentSwitch_apply_self G R C
        · exact componentSwitch_apply_of_disjoint R C (disjoint_of_isTwinTwoCut_ne hG (Ne.symm hRS))
      · rfl
    have hmapS : mapTwinTwoCut h S = S := Subtype.ext <| by
      rw [mapTwinTwoCut_apply_val]; change (twoTokenAutHom G h) S.1 = S.1; rw [hh, ← hx, hfix_S]
    obtain ⟨a, b, hab, hS, _⟩ := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
    have hcrit : ∀ C : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent,
        x.toAdd ⟨S, C⟩ = 1 ↔ h a = b := fun C ↦ by
      obtain ⟨⟨x₀, hxS⟩, hxC⟩ := C.exists_rep
      have hax : a ≠ x₀ := fun e ↦ hxS (e ▸ hS ▸ (mem_tokenPair_iff hab).mpr (.inl rfl))
      have hiff := b_mem_switchHom_tokenPair_iff hG hcard x.toAdd hab hS hxS hax
      change b ∈ (switchHom G hG hcard x (tokenPair hax)).1 ↔ _ at hiff
      change (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨x₀, hxS⟩ = C at hxC
      rw [hxC, hx, ← hh] at hiff
      change b ∈ (h.twoToken (tokenPair hax)).1 ↔ x.toAdd ⟨S, C⟩ = 1 at hiff
      rw [tokenGraph_two_apply_tokenPair, mem_tokenPair_iff] at hiff
      have hnot : h x₀ ∉ S.1.1 := by
        rw [← hmapS]; exact (mem_compl_mapTwinTwoCut_iff h S x₀).mpr hxS
      have hbhx : b ≠ h x₀ := fun e ↦ hnot (e ▸ hS ▸ (mem_tokenPair_iff hab).mpr (.inr rfl))
      simp only [hbhx, or_false, eq_comm (a := b)] at hiff
      exact hiff.symm
    have heq1 : x.toAdd ⟨S, C₁⟩ = 1 ↔ x.toAdd ⟨S, C₂⟩ = 1 := (hcrit C₁).trans (hcrit C₂).symm
    rcases zmod2_eq_zero_or_one (x.toAdd ⟨S, C₁⟩) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (x.toAdd ⟨S, C₂⟩) with h2 | h2 <;> simp_all
  · rw [← switchHom_map_blockSpan G hG hcard]; exact fun _ ⟨y, _, hy⟩ ↦ ⟨y, hy⟩

end SwitchModule

/-! ### 3. Coordinate Action, Quotients, and Dimension -/

section CoordinateAction

variable {V : Type*}

/-- Coordinate action of `\Aut(G)` on `Multiplicative (I_G \to \mathbb F_2)` given by
`(h \cdot \varepsilon)_{S, C} = \varepsilon_{h^{-1}(S), h^{-1}(C)}`. -/
def switchActionHom (G : SimpleGraph V) :
    (G ≃g G) →* MulAut (Multiplicative (CutComponentPair G → ZMod 2)) where
  toFun h :=
    { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd ∘ mapCutComponentPair h.symm)
      invFun := fun x ↦ Multiplicative.ofAdd (x.toAdd ∘ mapCutComponentPair h)
      left_inv := fun x ↦ Multiplicative.ext (funext fun p ↦ by simp [← mapCutComponentPair_symm])
      right_inv := fun x ↦ Multiplicative.ext (funext fun p ↦ by simp [← mapCutComponentPair_symm])
      map_mul' := fun _ _ ↦ Multiplicative.ext (funext fun _ ↦ rfl) }
  map_one' := by
    ext x p; change x.toAdd (mapCutComponentPair (Iso.refl : G ≃g G) p) = x.toAdd p
    rw [mapCutComponentPair_refl]; rfl
  map_mul' h₁ h₂ := by
    ext x p
    change x.toAdd (mapCutComponentPair (h₁ * h₂).symm p) =
      x.toAdd (mapCutComponentPair h₂.symm (mapCutComponentPair h₁.symm p))
    have hs : (h₁ * h₂).symm = h₁.symm.trans h₂.symm := rfl
    rw [hs, mapCutComponentPair_trans, Equiv.trans_apply]

/-- Definitional evaluation of `switchActionHom` on `Multiplicative.ofAdd ε`. -/
@[simp] theorem switchActionHom_apply_ofAdd (G : SimpleGraph V) (h : G ≃g G)
    (ε : CutComponentPair G → ZMod 2) :
    switchActionHom G h (Multiplicative.ofAdd ε) =
      Multiplicative.ofAdd (ε ∘ mapCutComponentPair h.symm) := by rfl

/-- Coordinatewise evaluation of `switchActionHom`. -/
@[simp] theorem toAdd_switchActionHom_apply (G : SimpleGraph V) (h : G ≃g G)
    (x : Multiplicative (CutComponentPair G → ZMod 2)) (p : CutComponentPair G) :
    (switchActionHom G h x).toAdd p = x.toAdd (mapCutComponentPair h.symm p) := by rfl

/-- `switchActionHom` permutes the block indicators `switchBlockVec`. -/
theorem switchActionHom_blockVec (G : SimpleGraph V) (h : G ≃g G) (S : twinTwoCuts G) :
    (switchActionHom G h (Multiplicative.ofAdd (switchBlockVec G S))).toAdd =
      switchBlockVec G (mapTwinTwoCut h S) := by
  ext ⟨R, C⟩
  simp only [toAdd_switchActionHom_apply, toAdd_ofAdd, mapCutComponentPair_apply]
  have hiff : mapTwinTwoCut h.symm R = S ↔ R = mapTwinTwoCut h S := by
    rw [← mapTwinTwoCut_symm]; exact (mapTwinTwoCut h).symm_apply_eq
  by_cases hR : R = mapTwinTwoCut h S
  · rw [switchBlockVec_apply_of_eq (p := ⟨R, C⟩) hR,
      switchBlockVec_apply_of_eq (p := ⟨mapTwinTwoCut h.symm R, _⟩) (hiff.mpr hR)]
  · rw [switchBlockVec_apply_of_ne (p := ⟨R, C⟩) hR,
      switchBlockVec_apply_of_ne (p := ⟨mapTwinTwoCut h.symm R, _⟩) (mt hiff.mp hR)]

/-- Conjugation formula `h^{(2)} \tau_\varepsilon (h^{(2)})^{-1} = \tau_{h \cdot \varepsilon}`. -/
theorem switchHom_conj {G : SimpleGraph V} [Finite V] (hG : G.Connected) (hcard : 5 ≤ Nat.card V)
    (h : G ≃g G) (x : Multiplicative (CutComponentPair G → ZMod 2)) :
    h.twoToken * switchHom G hG hcard x * (h.twoToken)⁻¹ =
      switchHom G hG hcard (switchActionHom G h x) := by
  classical
  let _ := finite_cutComponentPair G
  let inst := Fintype.ofFinite (CutComponentPair G)
  let ε := x.toAdd
  have hcomm_fn : ∀ f : CutComponentPair G → (G.twoTokenGraph ≃g G.twoTokenGraph),
      (∀ p, f p = 1 ∨ ∃ q : CutComponentPair G, f p = componentSwitch G q.1 q.2) →
      ((Finset.univ : Finset (CutComponentPair G)) : Set (CutComponentPair G)).Pairwise
        (Commute on f) :=
    fun f hf p _ q _ _ ↦ by
      dsimp only [Function.onFun]
      rcases hf p with hp | ⟨p', hp⟩ <;> rcases hf q with hq | ⟨q', hq⟩
      · rw [hp, hq]
      · rw [hp]; exact Commute.one_left _
      · rw [hq]; exact Commute.one_right _
      · rw [hp, hq]; exact componentSwitch_commute hG hcard p'.1 q'.1 p'.2 q'.2
  have hcomm1 := hcomm_fn (fun p ↦ if ε p = 1 then componentSwitch G p.1 p.2 else 1) fun p ↦ by
    by_cases hp : ε p = 1
    · exact .inr ⟨p, by split_ifs; rfl⟩
    · exact .inl (by split_ifs; rfl)
  have hcomm2 := hcomm_fn
    (fun p ↦ if (ε ∘ mapCutComponentPair h.symm) p = 1 then componentSwitch G p.1 p.2 else 1)
    fun p ↦ by
      by_cases hp : (ε ∘ mapCutComponentPair h.symm) p = 1
      · exact .inr ⟨p, by dsimp only [Function.comp_apply] at *; split_ifs; rfl⟩
      · exact .inl (by dsimp only [Function.comp_apply] at *; split_ifs; rfl)
  change h.twoToken * switchHom G hG hcard (Multiplicative.ofAdd ε) * (h.twoToken)⁻¹ =
    switchHom G hG hcard (switchActionHom G h (Multiplicative.ofAdd ε))
  rw [switchHom_apply_noncommProd G hG hcard inst ε hcomm1, switchActionHom_apply_ofAdd,
    switchHom_apply_noncommProd G hG hcard inst _ hcomm2]
  change (MulAut.conj h.twoToken).toMonoidHom (Finset.univ.noncommProd _ hcomm1) = _
  rw [Finset.map_noncommProd]
  dsimp only [Function.comp_def]
  have hrew : ∀ p : CutComponentPair G,
      (MulAut.conj h.twoToken).toMonoidHom
        (if ε p = 1 then componentSwitch G p.1 p.2 else 1) =
      if ε (mapCutComponentPair h.symm (mapCutComponentPair h p)) = 1
        then componentSwitch G (mapCutComponentPair h p).1 (mapCutComponentPair h p).2 else 1 := by
    intro p
    change h.twoToken * (if ε p = 1 then componentSwitch G p.1 p.2 else 1) * (h.twoToken)⁻¹ = _
    rw [← mapCutComponentPair_symm, (mapCutComponentPair h).symm_apply_apply]
    split_ifs
    · rw [mapCutComponentPair_apply]
      exact componentSwitch_mul_conj h p.1 p.2
    · simp
  have hcomm3 := hcomm_fn
    (fun p ↦ if ε (mapCutComponentPair h.symm (mapCutComponentPair h p)) = 1
      then componentSwitch G (mapCutComponentPair h p).1 (mapCutComponentPair h p).2 else 1)
    fun p ↦ by
      by_cases hp : ε (mapCutComponentPair h.symm (mapCutComponentPair h p)) = 1
      · exact .inr ⟨mapCutComponentPair h p, by split_ifs; rfl⟩
      · exact .inl (by split_ifs; rfl)
  refine (Finset.noncommProd_congr rfl (fun p _ ↦ hrew p)
    (fun _ hp _ hq hne ↦ (hcomm1 hp hq hne).map (MulAut.conj h.twoToken).toMonoidHom)).trans ?_
  exact noncommProd_equiv (mapCutComponentPair h) _ hcomm2 hcomm3

/-- The twin transposition subgroup `\mathcal T_G` acts trivially on `I_G`. -/
theorem twinTranspositionSubgroup_le_switchActionHom_ker {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) :
    twinTranspositionSubgroup G ≤ (switchActionHom G).ker := by
  rw [twinTranspositionSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨R, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  ext x ⟨S, C⟩
  change x.toAdd (mapCutComponentPair (cutSwapIso R).symm ⟨S, C⟩) = x.toAdd ⟨S, C⟩
  rw [cutSwapIso_symm]
  suffices hfix : mapCutComponentPair (cutSwapIso R) ⟨S, C⟩ = ⟨S, C⟩ by rw [hfix]
  obtain ⟨⟨y, hyS⟩, hyC⟩ := C.exists_rep
  have hC : C = (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨y, hyS⟩ := hyC.symm
  rw [mapCutComponentPair_apply, hC, mapComponent_mk]
  have hS_eq := mapTwinTwoCut_cutSwapIso hG R S
  have hy_not : cutSwapIso R y ∉ S.1.1 := by
    have := (mem_compl_mapTwinTwoCut_iff (cutSwapIso R) S y).mpr hyS; rwa [hS_eq] at this
  have hcomp : (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨cutSwapIso R y, hy_not⟩ =
      (G.induce (S.1.1 : Set V)ᶜ).connectedComponentMk ⟨y, hyS⟩ := by
    by_cases hRS : R = S
    · subst hRS; congr 1; exact Subtype.ext (cutSwapIso_apply_of_notMem R hyS)
    · by_cases hyR : y ∈ R.1.1
      · have hy'R := (IsTwinTwoCut.mem_cut_swap_equiv R y).mpr hyR
        have hyy' := cutSwapIso_ne_of_mem R hyR
        have hR_eq : R.1 = tokenPair hyy' :=
          ((isTwinTwoCut_of_mem R).isTwins_of_mem hyR hy'R hyy').1
        exact (same_component_of_ne_of_five_le_card hG hcard
          (Ne.symm hRS) hyy' hR_eq hyS hy_not).symm
      · congr 1; exact Subtype.ext (cutSwapIso_apply_of_notMem R hyR)
  rcases S with ⟨S_val, hS_prop⟩
  have hmk : ∀ {T₁ T₂ : twinTwoCuts G} (hT : T₁ = T₂) {u₁ u₂ : V} (hu : u₁ = u₂)
      (hm₁ : u₁ ∉ T₁.1.1) (hm₂ : u₂ ∉ T₂.1.1),
      (⟨T₁, (G.induce (T₁.1.1 : Set V)ᶜ).connectedComponentMk ⟨u₁, hm₁⟩⟩ : CutComponentPair G) =
        ⟨T₂, (G.induce (T₂.1.1 : Set V)ᶜ).connectedComponentMk ⟨u₂, hm₂⟩⟩ := by
    intro _ _ hT _ _ hu _ _; subst hT hu; rfl
  exact (hmk hS_eq rfl _ hy_not).trans (by rw [hcomp])

/-- Quotient action of `\Aut(G) / \mathcal T_G` on `Multiplicative (I_G \to \mathbb F_2)`. -/
noncomputable def quotientSwitchActionHom (G : SimpleGraph V) (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    ((G ≃g G) ⧸ twinTranspositionSubgroup G) →*
      MulAut (Multiplicative (CutComponentPair G → ZMod 2)) :=
  QuotientGroup.lift (twinTranspositionSubgroup G) (switchActionHom G)
    (twinTranspositionSubgroup_le_switchActionHom_ker hG hcard)

/-- Evaluation of `quotientSwitchActionHom` on a coset `QuotientGroup.mk h`. -/
@[simp] theorem quotientSwitchActionHom_mk (G : SimpleGraph V) (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (h : G ≃g G) :
    quotientSwitchActionHom G hG hcard (QuotientGroup.mk h) = switchActionHom G h := by
  dsimp only [quotientSwitchActionHom]; exact QuotientGroup.lift_mk' _ _ h

/-- `\Aut(G)^{(2)}` normalizes `\mathcal S_G`. -/
theorem switchSubgroup_normal_in_induced (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    (twoTokenAutHom G).range ≤ Subgroup.normalizer (switchSubgroup G hG hcard : Set _) := by
  rintro _ ⟨h, rfl⟩
  rw [Subgroup.mem_normalizer_iff]
  rintro s
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨switchActionHom G h x, hx ▸ (switchHom_conj hG hcard h x).symm⟩,
    fun ⟨x, hx⟩ ↦ ?_⟩
  have hinv : (h.twoToken)⁻¹ = (h⁻¹).twoToken := (map_inv (twoTokenAutHom G) h).symm
  have hs : s = (h⁻¹).twoToken * (h.twoToken * s * (h.twoToken)⁻¹) * ((h⁻¹).twoToken)⁻¹ := by
    rw [← hinv]
    simp only [inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  have hx' : h.twoToken * s * (h.twoToken)⁻¹ = switchHom G hG hcard x := hx.symm
  rw [hs, hx']
  exact ⟨switchActionHom G h⁻¹ x, (switchHom_conj hG hcard h⁻¹ x).symm⟩

/-- `\mathcal S_G` is normal in `\mathcal S_G \sqcup \Aut(G)^{(2)}`. -/
theorem switchSubgroup_normal_in_sup_induced (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    ((switchSubgroup G hG hcard).subgroupOf
      (switchSubgroup G hG hcard ⊔ (twoTokenAutHom G).range)).Normal where
  conj_mem _ hn g :=
    (Subgroup.mem_normalizer_iff.mp
      ((sup_le Subgroup.le_normalizer (switchSubgroup_normal_in_induced G hG hcard)) g.2) _).mp hn

/-- Linear quotient isomorphism
`\mathbb F_2^{I_G} / \bigoplus_S \langle \mathbf 1_S \rangle \cong
\bigoplus_S \mathbb F_2^{\pi_0(G - S)} / \langle \mathbf 1 \rangle`. -/
noncomputable def switchQuotientLinearEquiv (G : SimpleGraph V) [Finite V] :
    ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) ≃ₗ[ZMod 2]
      (∀ S : twinTwoCuts G,
        ((G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2) ⧸
          Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}) :=
  let _ := finite_twinTwoCuts G
  let _ := Fintype.ofFinite (twinTwoCuts G)
  let _ := Classical.decEq (twinTwoCuts G)
  let curry : (CutComponentPair G → ZMod 2) ≃ₗ[ZMod 2]
      (∀ S : twinTwoCuts G, (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2) :=
    { toFun := fun ε S C ↦ ε ⟨S, C⟩
      invFun := fun f p ↦ f p.1 p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmap : (switchBlockSpan G).map curry.toLinearMap =
      Submodule.pi Set.univ (fun S : twinTwoCuts G ↦
        Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}) := by
    ext f
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      Submodule.mem_span_singleton]
    constructor
    · rintro ⟨ε, hε, rfl⟩ S
      rw [mem_switchBlockSpan_iff] at hε
      let _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
        (isTwinTwoCut_of_mem S).nontrivial.to_nonempty
      let C₀ := Classical.arbitrary (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent
      refine ⟨ε ⟨S, C₀⟩, funext fun C ↦ ?_⟩
      dsimp only [LinearEquiv.coe_toLinearMap, curry]
      rw [Pi.smul_apply, smul_eq_mul, mul_one]
      exact (hε S C C₀).symm
    · intro hf
      refine ⟨curry.symm f, ?_, curry.apply_symm_apply f⟩
      rw [mem_switchBlockSpan_iff]
      intro S C₁ C₂
      obtain ⟨c, hc⟩ := hf S
      change f S C₁ = f S C₂
      rw [← hc]
      dsimp only [Pi.smul_apply, smul_eq_mul]
  (Submodule.Quotient.equiv _ _ curry hmap).trans (Submodule.quotientPi _)

/-- Normality of `\mathcal T_G^{(2)} \le \mathcal S_G` (since `\mathcal S_G` is abelian). -/
instance switchTwinSubgroup_normal (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    (((twinTranspositionSubgroup G).map (twoTokenAutHom G)).subgroupOf
      (switchSubgroup G hG hcard)).Normal where
  conj_mem n _ g := by
    rcases n.2 with ⟨x, hx⟩; rcases g.2 with ⟨y, hy⟩
    have hcomm : g * n * g⁻¹ = n := Subtype.ext <| by
      change g.1 * n.1 * g.1⁻¹ = n.1
      rw [← hx, ← hy, ← map_inv, ← map_mul, ← map_mul]
      congr 1; rw [mul_comm y x, mul_assoc, mul_inv_cancel, mul_one]
    rwa [hcomm]

/-- Group quotient isomorphism
`\mathbb F_2^{I_G} / \bigoplus_S \langle \mathbf 1_S \rangle \cong
\mathcal S_G / \mathcal T_G^{(2)}`. -/
noncomputable def switchQuotientMulEquiv (G : SimpleGraph V) [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) :
    Multiplicative ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) ≃*
      (switchSubgroup G hG hcard ⧸
        ((twinTranspositionSubgroup G).map (twoTokenAutHom G)).subgroupOf
          (switchSubgroup G hG hcard)) :=
  let K := ((twinTranspositionSubgroup G).map (twoTokenAutHom G)).subgroupOf
    (switchSubgroup G hG hcard)
  let baseAdd : (CutComponentPair G → ZMod 2) →+ Additive (switchSubgroup G hG hcard ⧸ K) :=
    { toFun := fun ε ↦ Additive.ofMul (QuotientGroup.mk
        (⟨switchHom G hG hcard (Multiplicative.ofAdd ε),
          (mem_switchSubgroup_iff G hG hcard _).mpr ⟨_, rfl⟩⟩ : switchSubgroup G hG hcard))
      map_zero' := by
        apply Additive.toMul.injective
        have h1 : (⟨switchHom G hG hcard 1,
            (mem_switchSubgroup_iff G hG hcard _).mpr ⟨1, rfl⟩⟩ :
            switchSubgroup G hG hcard) = 1 := Subtype.ext (map_one _)
        change (QuotientGroup.mk
          (⟨switchHom G hG hcard (Multiplicative.ofAdd 0), _⟩ : switchSubgroup G hG hcard) :
          switchSubgroup G hG hcard ⧸ K) = 1
        rw [ofAdd_zero, QuotientGroup.eq_one_iff, h1]
        exact K.one_mem
      map_add' := fun ε₁ ε₂ ↦ by
        apply Additive.toMul.injective
        change QuotientGroup.mk' K
            ⟨switchHom G hG hcard (Multiplicative.ofAdd (ε₁ + ε₂)), _⟩ =
          QuotientGroup.mk' K ⟨switchHom G hG hcard (Multiplicative.ofAdd ε₁), _⟩ *
          QuotientGroup.mk' K ⟨switchHom G hG hcard (Multiplicative.ofAdd ε₂), _⟩
        rw [← map_mul]
        congr 2; ext1; rw [ofAdd_add, map_mul] }
  have hker : (switchBlockSpan G).toAddSubgroup ≤ baseAdd.ker := fun ε hε ↦ by
    change (QuotientGroup.mk (⟨switchHom G hG hcard (Multiplicative.ofAdd ε),
      (mem_switchSubgroup_iff G hG hcard _).mpr ⟨_, rfl⟩⟩ : switchSubgroup G hG hcard) :
      switchSubgroup G hG hcard ⧸ K) = 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, ← switchHom_map_blockSpan G hG hcard]
    exact ⟨Multiplicative.ofAdd ε, hε, rfl⟩
  let liftedAdd : ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) →+
      Additive (switchSubgroup G hG hcard ⧸ K) :=
    QuotientAddGroup.lift (switchBlockSpan G).toAddSubgroup baseAdd hker
  let phi : Multiplicative ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) →*
      (switchSubgroup G hG hcard ⧸ K) :=
    { toFun := fun q ↦ (liftedAdd q.toAdd).toMul
      map_one' := by simp
      map_mul' := fun _ _ ↦ by simp }
  have hbij : Function.Bijective phi := by
    refine ⟨(injective_iff_map_eq_one phi).mpr ?_, fun q ↦ ?_⟩
    · intro q hq
      have hind : ∀ q₀ : (CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G,
          phi (Multiplicative.ofAdd q₀) = 1 → Multiplicative.ofAdd q₀ = 1 :=
        fun q₀ ↦ QuotientAddGroup.induction_on q₀ fun ε hε ↦ by
          change (QuotientGroup.mk (⟨switchHom G hG hcard (Multiplicative.ofAdd ε),
            (mem_switchSubgroup_iff G hG hcard _).mpr ⟨_, rfl⟩⟩ :
            switchSubgroup G hG hcard) : switchSubgroup G hG hcard ⧸ K) = 1 at hε
          rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
            ← switchHom_map_blockSpan G hG hcard, Subgroup.mem_map] at hε
          obtain ⟨y, hy, hy_eq⟩ := hε
          have hy_eq' : y = Multiplicative.ofAdd ε := switchHom_injective hG hcard hy_eq
          have hε_mem : ε ∈ switchBlockSpan G := by
            change y.toAdd ∈ switchBlockSpan G at hy
            rw [hy_eq'] at hy; exact hy
          change Multiplicative.ofAdd (Submodule.Quotient.mk ε) = 1
          rw [ofAdd_eq_one, Submodule.Quotient.mk_eq_zero]; exact hε_mem
      exact hind q.toAdd hq
    · induction q using QuotientGroup.induction_on with | H s =>
      rcases s with ⟨_, ⟨x, rfl⟩⟩
      exact ⟨Multiplicative.ofAdd (Submodule.Quotient.mk x.toAdd), rfl⟩
  MulEquiv.ofBijective phi hbij

/-- Evaluation of `switchQuotientMulEquiv` on a coset representative. -/
@[simp] theorem switchQuotientMulEquiv_mk_ofAdd {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (ε : CutComponentPair G → ZMod 2) :
    switchQuotientMulEquiv G hG hcard (Multiplicative.ofAdd (Submodule.Quotient.mk ε)) =
      QuotientGroup.mk
        (⟨switchHom G hG hcard (Multiplicative.ofAdd ε),
          (mem_switchSubgroup_iff G hG hcard _).mpr ⟨_, rfl⟩⟩ : switchSubgroup G hG hcard) := by
  rfl

private lemma finrank_component_quotient {G : SimpleGraph V} [Finite V] (S : twinTwoCuts G) :
    Module.finrank (ZMod 2)
      (((G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent → ZMod 2) ⧸
        Submodule.span (ZMod 2) {fun _ ↦ (1 : ZMod 2)}) =
      Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent - 1 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ := finite_connectedComponent (G.induce (S.1.1 : Set V)ᶜ)
  let _ := Fintype.ofFinite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent
  have hne : (fun _ : (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent ↦ (1 : ZMod 2)) ≠ 0 := by
    let _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
      (isTwinTwoCut_of_mem S).nontrivial.to_nonempty
    exact fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary _))
  rw [Submodule.finrank_quotient, Module.finrank_fintype_fun_eq_card, finrank_span_singleton hne,
    ← Nat.card_eq_fintype_card]

/-- Dimension of the switch quotient module:
`\sum_{S \in \mathcal Q_2(G)} (|\pi_0(G - S)| - 1)`. -/
theorem finrank_switchQuotient (G : SimpleGraph V) [Finite V] [Fintype (twinTwoCuts G)] :
    Module.finrank (ZMod 2) ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) =
      ∑ S : twinTwoCuts G,
        (Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent - 1) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : ∀ S : twinTwoCuts G, Finite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun S ↦ finite_connectedComponent _
  let _ : ∀ S : twinTwoCuts G, Fintype (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun S ↦ Fintype.ofFinite _
  rw [LinearEquiv.finrank_eq (switchQuotientLinearEquiv G), Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun S _ ↦ finrank_component_quotient S

/-- Dimension of the switch quotient module as a `Nat.card` difference
`|I_G| - |\mathcal Q_2(G)|`. -/
theorem finrank_switchQuotient_eq_sub (G : SimpleGraph V) [Finite V] :
    Module.finrank (ZMod 2) ((CutComponentPair G → ZMod 2) ⧸ switchBlockSpan G) =
      Nat.card (CutComponentPair G) - Nat.card (twinTwoCuts G) := by
  let _ := finite_twinTwoCuts G
  let _ := Fintype.ofFinite (twinTwoCuts G)
  have hfin : ∀ S : twinTwoCuts G, Finite (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun S ↦ finite_connectedComponent _
  let _ : ∀ S : twinTwoCuts G, Fintype (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun S ↦ Fintype.ofFinite _
  rw [finrank_switchQuotient G]
  have h1 : ∀ S : twinTwoCuts G, 1 ≤ Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
    fun S ↦ by
      let _ : Nonempty (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent :=
        (isTwinTwoCut_of_mem S).nontrivial.to_nonempty
      exact Nat.card_pos
  have hsum : ∑ S : twinTwoCuts G,
        (Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent - 1) =
      (∑ S : twinTwoCuts G, Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent) -
        ∑ _S : twinTwoCuts G, 1 := by
    rw [← Nat.add_sub_cancel (∑ S : twinTwoCuts G,
        (Nat.card (G.induce (S.1.1 : Set V)ᶜ).ConnectedComponent - 1)) (∑ _S : twinTwoCuts G, 1)]
    congr 1; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun S _ ↦ Nat.sub_add_cancel (h1 S)
  rw [hsum]; congr 1
  · simp_rw [Nat.card_eq_fintype_card]; exact Fintype.card_sigma.symm
  · simp [Nat.card_eq_fintype_card]

end CoordinateAction

end Papers.arxiv_2610_14135
