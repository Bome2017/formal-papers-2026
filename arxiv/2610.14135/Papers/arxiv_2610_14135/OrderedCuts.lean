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

public import Papers.arxiv_2610_14135.SwitchModule
public import Mathlib.GroupTheory.Complement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Ordered Cuts and Semidirect Product Decomposition

Formalization under standard Lean axioms of Corollary `\label{cor:ordered-cuts}` from Section 9
of Yuanming Luo and Hao Hu, *Reconstruction and Symmetry of Two-Token Graphs* (`arXiv:2610.14135v1`,
`Reconstruction_and_Symmetry_of_Two_Token_Graphs.tex`).

## Main declarations

- `CutOrdering`, `nonempty_cutOrdering`
- `orderedCutAutSubgroup`, `orderedCutAutSubgroup_def`, `mem_orderedCutAutSubgroup_iff`
- `isComplement'_twinTransposition_orderedCutAut`
- `aut_mulEquiv_semidirect_orderedCut`
- `orderedCutAut_mulEquiv_quotient`, `orderedCutAut_mulEquiv_quotient_apply`
- `switch_sup_orderedCut_mulEquiv_semidirect`,
  `switch_sup_orderedCut_mulEquiv_semidirect_inl`,
  `switch_sup_orderedCut_mulEquiv_semidirect_inr_mk`
- `switchSubgroup_sup_orderedCut_eq_sup_induced`
-/

public section

namespace Papers.arxiv_2610_14135

open SimpleGraph Function

private lemma isTwinTwoCut_of_mem {V : Type*} {G : SimpleGraph V} (S : twinTwoCuts G) :
    IsTwinTwoCut G S.1 := (mem_twinTwoCuts_iff G S.1).mp S.2

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  match a with
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 2 n))

section OrderedCuts

variable {V : Type*}

/-- Choice of an ordered pair `O(S) = (a_S, b_S)` for each twin `2`-cut `S = \{a_S, b_S\}`. -/
abbrev CutOrdering (G : SimpleGraph V) :=
  ∀ S : twinTwoCuts G, {p : V × V // ∃ h : p.1 ≠ p.2, S.1 = tokenPair h}

/-- Every graph admits a `CutOrdering`. -/
theorem nonempty_cutOrdering (G : SimpleGraph V) : Nonempty (CutOrdering G) :=
  ⟨fun S ↦
    let hex := (isTwinTwoCut_of_mem S).exists_tokenPair_eq
    ⟨(hex.choose, hex.choose_spec.choose),
      hex.choose_spec.choose_spec.choose, hex.choose_spec.choose_spec.choose_spec.1⟩⟩

/-- The subgroup `\Aut(G; O)` of graph automorphisms preserving the chosen ordering `O`. -/
def orderedCutAutSubgroup (G : SimpleGraph V) (O : CutOrdering G) : Subgroup (G ≃g G) where
  carrier := {h | ∀ S : twinTwoCuts G,
    h (O S).1.1 = (O (mapTwinTwoCut h S)).1.1 ∧ h (O S).1.2 = (O (mapTwinTwoCut h S)).1.2}
  mul_mem' {h₁ h₂} hh₁ hh₂ S := by
    have hm : mapTwinTwoCut (h₁ * h₂) S = mapTwinTwoCut h₁ (mapTwinTwoCut h₂ S) := by
      have hmul : h₁ * h₂ = h₂.trans h₁ := rfl
      rw [hmul, mapTwinTwoCut_trans, Equiv.trans_apply]
    rw [hm]; simp only [RelIso.mul_apply]
    exact ⟨by rw [(hh₂ S).1, (hh₁ _).1], by rw [(hh₂ S).2, (hh₁ _).2]⟩
  one_mem' S := by
    have h1 : mapTwinTwoCut (1 : G ≃g G) S = S := by
      change mapTwinTwoCut (Iso.refl : G ≃g G) S = S; simp
    rw [h1]; exact ⟨rfl, rfl⟩
  inv_mem' {h} hh S := by
    have hT : mapTwinTwoCut h (mapTwinTwoCut h.symm S) = S := by
      rw [← mapTwinTwoCut_symm]; exact (mapTwinTwoCut h).apply_symm_apply S
    obtain ⟨h1, h2⟩ := hh (mapTwinTwoCut h.symm S)
    rw [hT] at h1 h2
    have hinv : h⁻¹ = h.symm := rfl
    rw [hinv]
    exact ⟨h.symm_apply_eq.mpr h1.symm, h.symm_apply_eq.mpr h2.symm⟩

/-- Definitional characterization of `orderedCutAutSubgroup`. -/
theorem orderedCutAutSubgroup_def (G : SimpleGraph V) (O : CutOrdering G) :
    (orderedCutAutSubgroup G O : Set (G ≃g G)) = {h | ∀ S : twinTwoCuts G,
      h (O S).1.1 = (O (mapTwinTwoCut h S)).1.1 ∧ h (O S).1.2 = (O (mapTwinTwoCut h S)).1.2} := by
  rfl

/-- Membership characterization for `orderedCutAutSubgroup`. -/
@[simp] theorem mem_orderedCutAutSubgroup_iff (G : SimpleGraph V) (O : CutOrdering G)
    (h : G ≃g G) :
    h ∈ orderedCutAutSubgroup G O ↔ ∀ S : twinTwoCuts G,
      h (O S).1.1 = (O (mapTwinTwoCut h S)).1.1 ∧
        h (O S).1.2 = (O (mapTwinTwoCut h S)).1.2 := by
  rfl

/-- `\mathcal T_G` and `\Aut(G; O)` are complementary subgroups of `\Aut(G)`. -/
theorem isComplement'_twinTransposition_orderedCutAut {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (O : CutOrdering G) :
    (twinTranspositionSubgroup G).IsComplement' (orderedCutAutSubgroup G O) := by
  classical
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [disjoint_iff, eq_bot_iff]
    rintro d ⟨hdT, hdO⟩
    rw [← twinTranspositionHom_range hG] at hdT
    obtain ⟨x, rfl⟩ := hdT
    have hx : x.toAdd = 0 := funext fun S ↦ by
      obtain ⟨hab, hS⟩ := (O S).2
      have hfix := mapTwinTwoCut_of_mem_twinTranspositionSubgroup hG
        (twinTranspositionHom_mem hG x) S
      have ho1 := (hdO S).1
      rw [hfix] at ho1
      have hcut := twinTranspositionHom_apply_cut hG x.toAdd S hab hS
      change twinTranspositionHom G hG x (O S).1.1 = _ at hcut
      rw [ho1] at hcut
      rw [Pi.zero_apply]
      exact (zmod2_eq_zero_or_one (x.toAdd S)).resolve_right fun h1 ↦
        hab (hcut.trans (ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim))
    change twinTranspositionHom G hG (Multiplicative.ofAdd x.toAdd) = 1
    rw [hx, ofAdd_zero, map_one]
  · rw [Set.eq_univ_iff_forall]
    intro h
    let ε : twinTwoCuts G → ZMod 2 := fun T ↦
      if h (O (mapTwinTwoCut h.symm T)).1.1 = (O T).1.1 then 0 else 1
    let d := twinTranspositionHom G hG (Multiplicative.ofAdd ε)
    have hd_sq : d * d = 1 := by
      change twinTranspositionHom G hG _ * twinTranspositionHom G hG _ = 1
      rw [← map_mul, ← ofAdd_add]
      have h11 : (1 : ZMod 2) + 1 = 0 := rfl
      have h0 : ε + ε = 0 := funext fun T ↦ by
        rcases zmod2_eq_zero_or_one (ε T) with hT | hT <;> simp [hT, h11]
      simp [h0]
    refine ⟨d, twinTranspositionHom_mem hG _, d * h, ?_, ?_⟩
    · intro S
      let T := mapTwinTwoCut h S
      have hST : mapTwinTwoCut h.symm T = S := by
        dsimp [T]; rw [← mapTwinTwoCut_symm]; exact (mapTwinTwoCut h).symm_apply_apply S
      have hmap_dh : mapTwinTwoCut (d * h) S = T := by
        have hmul : d * h = h.trans d := rfl
        rw [hmul, mapTwinTwoCut_trans, Equiv.trans_apply]
        exact mapTwinTwoCut_of_mem_twinTranspositionSubgroup hG (twinTranspositionHom_mem hG _) T
      rw [hmap_dh]
      obtain ⟨hTab, hT⟩ := (O T).2
      obtain ⟨hSab, hS⟩ := (O S).2
      let u₁ := (O S).1.1
      let u₂ := (O S).1.2
      have hmem : ∀ v ∈ S.1.1, h v ∈ T.1.1 := fun v hv ↦
        by_contra fun hn ↦ (mem_compl_mapTwinTwoCut_iff h S v).mp hn hv
      have hu1S : u₁ ∈ S.1.1 := Eq.mp (congrArg (fun t : {s : Finset V // s.card = 2} ↦
        u₁ ∈ t.1) hS.symm) ((mem_tokenPair_iff hSab).mpr (.inl rfl))
      have hu2S : u₂ ∈ S.1.1 := Eq.mp (congrArg (fun t : {s : Finset V // s.card = 2} ↦
        u₂ ∈ t.1) hS.symm) ((mem_tokenPair_iff hSab).mpr (.inr rfl))
      have hmem1 : h u₁ ∈ (tokenPair hTab).1 :=
        Eq.mp (congrArg (fun t : {s : Finset V // s.card = 2} ↦ h u₁ ∈ t.1) hT) (hmem u₁ hu1S)
      have hmem2 : h u₂ ∈ (tokenPair hTab).1 :=
        Eq.mp (congrArg (fun t : {s : Finset V // s.card = 2} ↦ h u₂ ∈ t.1) hT) (hmem u₂ hu2S)
      rw [mem_tokenPair_iff] at hmem1 hmem2
      have hne12 : h u₁ ≠ h u₂ := h.injective.ne hSab
      simp only [RelIso.mul_apply]
      have hd1 := twinTranspositionHom_apply_cut hG ε T hTab hT
      have hd2 := twinTranspositionHom_apply_cut hG ε T hTab.symm (hT.trans (tokenPair_comm hTab))
      by_cases hcond : h (O S).1.1 = (O T).1.1
      · have hεT : ε T = 0 := by
          dsimp [ε]; rw [hST]; exact ite_eq_left_iff.mpr fun hn ↦ (hn hcond).elim
        have hcond2 := hmem2.resolve_left fun e ↦ hne12 (hcond.trans e.symm)
        rw [hεT] at hd1 hd2
        exact ⟨by rw [hcond, hd1]; simp, by rw [hcond2, hd2]; simp⟩
      · have hεT : ε T = 1 := by
          dsimp [ε]; rw [hST]; exact ite_eq_right_iff.mpr fun hc ↦ (hcond hc).elim
        have hcond1 := hmem1.resolve_left hcond
        have hcond2 := hmem2.resolve_right fun e ↦ hne12 (hcond1.trans e.symm)
        rw [hεT, ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim] at hd1 hd2
        exact ⟨by rw [hcond1, hd2], by rw [hcond2, hd1]⟩
    · change d * (d * h) = h; rw [← mul_assoc, hd_sq, one_mul]

/-- Semidirect product decomposition `\Aut(G) \cong \mathcal T_G \rtimes \Aut(G; O)`. -/
noncomputable def aut_mulEquiv_semidirect_orderedCut {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (O : CutOrdering G) :
    twinTranspositionSubgroup G ⋊[(twinTranspositionSubgroup G).normalizerMonoidHom.comp
      (Subgroup.inclusion ((twinTranspositionSubgroup G).normalizer_eq_top ▸ le_top))]
      orderedCutAutSubgroup G O ≃* (G ≃g G) :=
  SemidirectProduct.mulEquivSubgroup (isComplement'_twinTransposition_orderedCutAut hG O)

/-- Quotient isomorphism `\Aut(G; O) \cong \Aut(G) / \mathcal T_G`. -/
noncomputable def orderedCutAut_mulEquiv_quotient {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (O : CutOrdering G) :
    orderedCutAutSubgroup G O ≃* ((G ≃g G) ⧸ twinTranspositionSubgroup G) :=
  ((isComplement'_twinTransposition_orderedCutAut hG O).symm.QuotientMulEquiv).symm

/-- `orderedCutAut_mulEquiv_quotient` sends `k` to its coset `QuotientGroup.mk k.1`. -/
@[simp] theorem orderedCutAut_mulEquiv_quotient_apply {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (O : CutOrdering G) (k : orderedCutAutSubgroup G O) :
    orderedCutAut_mulEquiv_quotient hG O k = QuotientGroup.mk k.1 := by
  dsimp only [orderedCutAut_mulEquiv_quotient]
  rw [Subgroup.IsComplement'.QuotientMulEquiv_symm_apply]
  rfl

private noncomputable def switchSupLeftHom {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    Multiplicative (CutComponentPair G → ZMod 2) →*
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G)) :=
  (switchHom G hG hcard).codRestrict _ fun x ↦
    Subgroup.mem_sup_left ((mem_switchSubgroup_iff G hG hcard _).mpr ⟨x, rfl⟩)

private noncomputable def switchSupRightHom {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    ((G ≃g G) ⧸ twinTranspositionSubgroup G) →*
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G)) :=
  (((twoTokenAutHom G).comp (orderedCutAutSubgroup G O).subtype).comp
    (orderedCutAut_mulEquiv_quotient hG O).symm.toMonoidHom).codRestrict _ fun q ↦
      Subgroup.mem_sup_right ⟨((orderedCutAut_mulEquiv_quotient hG O).symm q).1,
        ((orderedCutAut_mulEquiv_quotient hG O).symm q).2, rfl⟩

private lemma switchSupRightHom_apply_quot {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) (k : orderedCutAutSubgroup G O) :
    (switchSupRightHom hG hcard O (orderedCutAut_mulEquiv_quotient hG O k) :
        G.twoTokenGraph ≃g G.twoTokenGraph) = k.1.twoToken := by
  change (((orderedCutAut_mulEquiv_quotient hG O).symm
    (orderedCutAut_mulEquiv_quotient hG O k)).1).twoToken = k.1.twoToken
  rw [(orderedCutAut_mulEquiv_quotient hG O).symm_apply_apply k]

private lemma switchSup_conj {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G)
    (q : (G ≃g G) ⧸ twinTranspositionSubgroup G) :
    (switchSupLeftHom hG hcard O).comp (quotientSwitchActionHom G hG hcard q).toMonoidHom =
      (MulAut.conj (switchSupRightHom hG hcard O q)).toMonoidHom.comp
        (switchSupLeftHom hG hcard O) := by
  refine MonoidHom.ext fun x ↦ Subtype.ext <| ?_
  obtain ⟨k, rfl⟩ := (orderedCutAut_mulEquiv_quotient hG O).surjective q
  change switchHom G hG hcard
      (quotientSwitchActionHom G hG hcard (orderedCutAut_mulEquiv_quotient hG O k) x) =
    (switchSupRightHom hG hcard O (orderedCutAut_mulEquiv_quotient hG O k) :
        G.twoTokenGraph ≃g G.twoTokenGraph) *
      switchHom G hG hcard x *
      ((switchSupRightHom hG hcard O (orderedCutAut_mulEquiv_quotient hG O k) :
          G.twoTokenGraph ≃g G.twoTokenGraph))⁻¹
  rw [switchSupRightHom_apply_quot hG hcard O k, orderedCutAut_mulEquiv_quotient_apply,
    quotientSwitchActionHom_mk]
  exact (switchHom_conj hG hcard k.1 x).symm

private noncomputable def switchSupLift {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    Multiplicative (CutComponentPair G → ZMod 2) ⋊[quotientSwitchActionHom G hG hcard]
        ((G ≃g G) ⧸ twinTranspositionSubgroup G) →*
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G)) :=
  SemidirectProduct.lift (switchSupLeftHom hG hcard O) (switchSupRightHom hG hcard O)
    (switchSup_conj hG hcard O)

private lemma switchSupLift_bijective {G : SimpleGraph V} [Finite V] (hG : G.Connected)
    (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    Function.Bijective (switchSupLift hG hcard O) := by
  let S := switchSubgroup G hG hcard
  let K := (orderedCutAutSubgroup G O).map (twoTokenAutHom G)
  have hdisj : Disjoint S K := by
    rw [disjoint_iff, eq_bot_iff]
    rintro α ⟨hαS, ⟨k, hkO, rfl⟩⟩
    have hinf : twoTokenAutHom G k ∈ S ⊓ (twoTokenAutHom G).range := ⟨hαS, ⟨k, rfl⟩⟩
    rw [switchSubgroup_inf_induced G hG hcard, Subgroup.mem_map] at hinf
    obtain ⟨t, htT, htk⟩ := hinf
    have heq := twoToken_injective (by omega) htk
    subst heq
    have hd : t ∈ twinTranspositionSubgroup G ⊓ orderedCutAutSubgroup G O := ⟨htT, hkO⟩
    rw [(isComplement'_twinTransposition_orderedCutAut hG O).disjoint.eq_bot] at hd
    rw [Subgroup.mem_bot.mp hd]; exact map_one (twoTokenAutHom G)
  refine ⟨(injective_iff_map_eq_one (switchSupLift hG hcard O)).mpr ?_, fun y ↦ ?_⟩
  · rintro ⟨x, q⟩ hxq
    obtain ⟨k, rfl⟩ := (orderedCutAut_mulEquiv_quotient hG O).surjective q
    have hmul : switchHom G hG hcard x * k.1.twoToken = 1 := by
      have hv : (switchSupLift hG hcard O ⟨x, orderedCutAut_mulEquiv_quotient hG O k⟩ :
          G.twoTokenGraph ≃g G.twoTokenGraph) = 1 := congrArg Subtype.val hxq
      change switchHom G hG hcard x *
          (switchSupRightHom hG hcard O (orderedCutAut_mulEquiv_quotient hG O k) :
            G.twoTokenGraph ≃g G.twoTokenGraph) = 1 at hv
      rwa [switchSupRightHom_apply_quot hG hcard O k] at hv
    have heq_inv : switchHom G hG hcard x = (k.1.twoToken)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    have hmem : switchHom G hG hcard x ∈ S ⊓ K :=
      ⟨(mem_switchSubgroup_iff G hG hcard _).mpr ⟨x, rfl⟩,
        by rw [heq_inv]; exact K.inv_mem ⟨k.1, k.2, rfl⟩⟩
    rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
    have hx1 : x = 1 := switchHom_injective hG hcard (hmem.trans (map_one _).symm)
    have hk1 : k.1.twoToken = 1 := by simpa [hmem] using heq_inv.symm
    have hk_id : k.1 = 1 :=
      twoToken_injective (by omega) (hk1.trans (map_one (twoTokenAutHom G)).symm)
    have hq1 : orderedCutAut_mulEquiv_quotient hG O k = 1 := by
      rw [orderedCutAut_mulEquiv_quotient_apply, hk_id, QuotientGroup.mk_one]
    ext <;> simp [hx1, hq1]
  · have hrange : S ⊔ K ≤ (switchSupLift hG hcard O).range.map (S ⊔ K).subtype := sup_le
      (fun _ hxS ↦ let ⟨x, hx⟩ := (mem_switchSubgroup_iff G hG hcard _).mp hxS
        ⟨switchSupLeftHom hG hcard O x,
          ⟨SemidirectProduct.inl x, by simp [switchSupLift]⟩, hx⟩)
      (fun _ ⟨k, hk, hk2⟩ ↦ ⟨switchSupRightHom hG hcard O
          (orderedCutAut_mulEquiv_quotient hG O ⟨k, hk⟩),
        ⟨SemidirectProduct.inr (orderedCutAut_mulEquiv_quotient hG O ⟨k, hk⟩),
          by simp [switchSupLift]⟩,
        (switchSupRightHom_apply_quot hG hcard O ⟨k, hk⟩).trans hk2⟩)
    obtain ⟨z, ⟨w, rfl⟩, hzy⟩ := hrange y.2
    exact ⟨w, Subtype.ext hzy⟩

/-- Semidirect product decomposition of `\mathcal S_G \Aut(G; O)^{(2)}`. -/
noncomputable def switch_sup_orderedCut_mulEquiv_semidirect {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    Multiplicative (CutComponentPair G → ZMod 2) ⋊[quotientSwitchActionHom G hG hcard]
        ((G ≃g G) ⧸ twinTranspositionSubgroup G) ≃*
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G) :
        Subgroup (G.twoTokenGraph ≃g G.twoTokenGraph)) :=
  MulEquiv.ofBijective (switchSupLift hG hcard O) (switchSupLift_bijective hG hcard O)

/-- Evaluation of `switch_sup_orderedCut_mulEquiv_semidirect` on `inl x`. -/
@[simp] theorem switch_sup_orderedCut_mulEquiv_semidirect_inl {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (O : CutOrdering G)
    (x : Multiplicative (CutComponentPair G → ZMod 2)) :
    ((switch_sup_orderedCut_mulEquiv_semidirect hG hcard O (SemidirectProduct.inl x) :
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G))) :
        G.twoTokenGraph ≃g G.twoTokenGraph) = switchHom G hG hcard x := by
  dsimp only [switch_sup_orderedCut_mulEquiv_semidirect]
  rw [MulEquiv.ofBijective_apply]
  change (switchSupLift hG hcard O (SemidirectProduct.inl x) :
    G.twoTokenGraph ≃g G.twoTokenGraph) = _
  dsimp only [switchSupLift]
  rw [SemidirectProduct.lift_inl]; rfl

/-- Evaluation of `switch_sup_orderedCut_mulEquiv_semidirect` on `inr (mk k)`. -/
@[simp] theorem switch_sup_orderedCut_mulEquiv_semidirect_inr_mk {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (O : CutOrdering G)
    (k : orderedCutAutSubgroup G O) :
    ((switch_sup_orderedCut_mulEquiv_semidirect hG hcard O
      (SemidirectProduct.inr (QuotientGroup.mk k.1)) :
      ↥(switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G))) :
        G.twoTokenGraph ≃g G.twoTokenGraph) = k.1.twoToken := by
  dsimp only [switch_sup_orderedCut_mulEquiv_semidirect]
  have hk : QuotientGroup.mk k.1 = orderedCutAut_mulEquiv_quotient hG O k :=
    (orderedCutAut_mulEquiv_quotient_apply hG O k).symm
  rw [MulEquiv.ofBijective_apply, hk]
  change (switchSupLift hG hcard O
      (SemidirectProduct.inr (orderedCutAut_mulEquiv_quotient hG O k)) :
    G.twoTokenGraph ≃g G.twoTokenGraph) = _
  dsimp only [switchSupLift]
  rw [SemidirectProduct.lift_inr]
  exact switchSupRightHom_apply_quot hG hcard O k

/-- `\mathcal S_G \sqcup \Aut(G; O)^{(2)} = \mathcal S_G \sqcup \Aut(G)^{(2)}`. -/
theorem switchSubgroup_sup_orderedCut_eq_sup_induced {G : SimpleGraph V} [Finite V]
    (hG : G.Connected) (hcard : 5 ≤ Nat.card V) (O : CutOrdering G) :
    switchSubgroup G hG hcard ⊔ (orderedCutAutSubgroup G O).map (twoTokenAutHom G) =
      switchSubgroup G hG hcard ⊔ (twoTokenAutHom G).range := by
  refine le_antisymm (sup_le le_sup_left fun _ ⟨k, _, hk⟩ ↦ Subgroup.mem_sup_right ⟨k, hk⟩)
    (sup_le le_sup_left ?_)
  rintro _ ⟨h, rfl⟩
  obtain ⟨⟨⟨t, ht⟩, ⟨k, hk⟩⟩, htk⟩ :=
    (isComplement'_twinTransposition_orderedCutAut hG O).existsUnique h
  have htk' : t * k = h := htk.1
  rw [← htk', map_mul]
  refine Subgroup.mul_mem _ (Subgroup.mem_sup_left ?_) (Subgroup.mem_sup_right ⟨k, hk, rfl⟩)
  have ht2 : (twoTokenAutHom G) t ∈ switchSubgroup G hG hcard ⊓ (twoTokenAutHom G).range := by
    rw [switchSubgroup_inf_induced G hG hcard]
    exact ⟨t, ht, rfl⟩
  exact ht2.1

end OrderedCuts

end Papers.arxiv_2610_14135
