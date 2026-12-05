module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.CoreTreeSobriety
public import Papers.arxiv_2609_39246.DiagonalIrreducibleProduct
public import Papers.arxiv_2609_39246.FactorP1CoreEmbedding
public import Papers.arxiv_2609_39246.FactorP1Decomposition
public import Papers.arxiv_2609_39246.FactorP2Sobriety

/-!
# Scott Sobriety of $\Sigma \Gamma P_1$, $\Sigma \Gamma P_2$, and Co-frame Counterexample

This module completes the proof of **Theorem 4.9** (Claims 1–5 and Subclaim 4.5) and establishes
the unconditional **Lemma 4.10**, unconditional **Theorem 4.11**, and the main co-frame
counterexample theorem of Zhengmao He, "The product of two Scott sober complete lattices is not
always Scott sober" (`arXiv:2609.39246`, compiled lines 192–197, 648–722, 979–1000, 1056–1059).

## Main declarations

- `Papers.arxiv_2609_39246.quasiSober_gamma_subtype_of_subset_baseLeLevelP1_of_subclaim44`
  (Theorem 4.9, Claim 4 and Subclaim 4.5).
- `Papers.arxiv_2609_39246.quasiSober_gamma_dcpoP1_of_subclaim44` (Theorem 4.9, Claims 1–5).
- `Papers.arxiv_2609_39246.quasiSober_gamma_dcpoP1` (Theorem 4.9, unconditional).
- `Papers.arxiv_2609_39246.quasiSober_gamma_subtype_leLevel` (Lemma 4.10, unconditional).
- `Papers.arxiv_2609_39246.quasiSober_gamma_dcpoP2` (Theorem 4.11, unconditional).
- `Papers.arxiv_2609_39246.exists_coframe_quasiSober_not_prod_quasiSober` (Introduction main
  result: existence of two Scott-sober co-frames whose binary product is not Scott-sober).

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Introduction (lines 192–197) and Section "Main Results", Proof of Theorem 4.9, Lemma 4.10, and
  Theorem 4.11 (compiled lines 648–722, 979–1000, 1056–1059).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Order-Isomorphism Invariance and Subdcpo Helpers -/

private lemma isClosed_withScott_image_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {s : Set P} (hs : IsClosed (WithScott.ofScott ⁻¹' s)) :
    IsClosed (WithScott.ofScott ⁻¹' (e '' s)) := by
  rw [isClosed_withScott_iff] at hs ⊢
  refine ⟨?_, ?_⟩
  · rintro a y hyx ⟨x, hxs, hxy⟩
    have hxy' : e x = a := hxy
    refine ⟨e.symm y, hs.1 (e.symm_apply_le.mpr (hxy' ▸ hyx)) hxs, e.apply_symm_apply y⟩
  · intro D hDne hDdir u hu hDsub
    have himg : IsLUB (e.symm '' D) (e.symm u) :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.symm.monotone (hu.1 hd),
       fun b hb ↦ e.symm_apply_le.mpr (hu.2 fun x hx ↦ e.symm_apply_le.mp (hb ⟨x, hx, rfl⟩))⟩
    refine ⟨e.symm u, hs.2 (hDne.image e.symm)
      (directedOn_image.mpr (hDdir.mono' fun _ _ _ _ h ↦ e.symm.monotone h)) himg ?_,
      e.apply_symm_apply u⟩
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x, hxs, hxd⟩ := hDsub hd
    have hxd' : e x = d := hxd
    rw [← hxd', e.symm_apply_apply]
    exact hxs

private def mapGammaOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : Gamma P ≃o Gamma Q where
  toFun G :=
    ⟨WithScott.ofScott ⁻¹' (e '' gCarrier G), isClosed_withScott_image_orderIso e G.isClosed⟩
  invFun H :=
    ⟨WithScott.ofScott ⁻¹' (e.symm '' gCarrier H),
      isClosed_withScott_image_orderIso e.symm H.isClosed⟩
  left_inv G := by
    ext x
    change WithScott.ofScott x ∈ e.symm '' (e '' gCarrier G) ↔ x ∈ (G : Set (WithScott P))
    simp
  right_inv H := by
    ext y
    change WithScott.ofScott y ∈ e '' (e.symm '' gCarrier H) ↔ y ∈ (H : Set (WithScott Q))
    simp
  map_rel_iff' {G₁ G₂} := by
    change (WithScott.ofScott ⁻¹' (e '' gCarrier G₁)) ⊆
        (WithScott.ofScott ⁻¹' (e '' gCarrier G₂)) ↔
      (G₁ : Set (WithScott P)) ⊆ (G₂ : Set (WithScott P))
    refine ⟨fun h x hx ↦ ?_, fun h _ ⟨y, hy, hyx⟩ ↦ ⟨y, h hy, hyx⟩⟩
    obtain ⟨y, hy, hxy⟩ := h (⟨WithScott.ofScott x, hx, rfl⟩ :
      e (WithScott.ofScott x) ∈ e '' gCarrier G₁)
    have hyx : y = WithScott.ofScott x := e.injective hxy
    change WithScott.ofScott x ∈ gCarrier G₂
    rw [← hyx]
    exact hy

private lemma scottContinuous_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : ScottContinuous e := fun _ _ _ _ hu ↦
  ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.monotone (hu.1 hd),
   fun _ hb ↦ e.le_symm_apply.mp (hu.2 fun d hd ↦ e.le_symm_apply.mpr (hb ⟨d, hd, rfl⟩))⟩

private lemma quasiSober_gamma_iff_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : QuasiSober (WithScott (Gamma P)) ↔ QuasiSober (WithScott (Gamma Q)) :=
  quasiSober_withScott_iff_of_orderIso (mapGammaOfOrderIso e)

private lemma directedSupClosed_baseLeLevel {n₀ : ℕ} {D : Set DcpoP1} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : DcpoP1} (hu : IsLUB D u)
    (hDsub : D ⊆ baseLeLevelP1 n₀) : u ∈ baseLeLevelP1 n₀ := by
  let D_B : Set BaseB := {b : BaseB | DcpoP1.base b ∈ D}
  have hD_eq : D = DcpoP1.base '' D_B := by
    ext x
    refine ⟨fun hx ↦ ?_, fun ⟨b, hb, hbx⟩ ↦ hbx ▸ hb⟩
    obtain ⟨b, _, rfl⟩ := mem_baseLeLevelP1_iff.mp (hDsub hx)
    exact ⟨b, hx, rfl⟩
  have hDBne : D_B.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hDne
    obtain ⟨b₀, _, rfl⟩ := mem_baseLeLevelP1_iff.mp (hDsub hx₀)
    exact ⟨b₀, hx₀⟩
  have hDBdir : DirectedOn (· ≤ ·) D_B := fun b₁ hb₁ b₂ hb₂ ↦ by
    obtain ⟨w, hw, h₁, h₂⟩ := hDdir (DcpoP1.base b₁) hb₁ (DcpoP1.base b₂) hb₂
    obtain ⟨bw, _, rfl⟩ := mem_baseLeLevelP1_iff.mp (hDsub hw)
    exact ⟨bw, hw, h₁, h₂⟩
  obtain ⟨u_B, hu_B⟩ := exists_isLUB_baseB hDBne hDBdir
  have hu_B_mem : u_B ∈ leLevelSetB n₀ := by
    refine (isClosed_withScott_iff.mp (isClosed_withScott_leLevelSetB n₀)).2
      hDBne hDBdir hu_B fun b hb ↦ ?_
    obtain ⟨b', hb', hbeq⟩ := mem_baseLeLevelP1_iff.mp (hDsub hb)
    exact DcpoP1.base.inj hbeq ▸ hb'
  exact (hu.unique (hD_eq ▸ (base_isLUB_iff hDBne).mpr hu_B)) ▸ ⟨u_B, hu_B_mem, rfl⟩

private lemma isDirectedComplete_baseLeLevelP1 (n₀ : ℕ) :
    Order.IsDirectedComplete (baseLeLevelP1 n₀) where
  exists_isLUB D hDne hDdir := by
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have humem : u ∈ baseLeLevelP1 n₀ :=
      directedSupClosed_baseLeLevel (hDne.image Subtype.val)
        (directedOn_image.mpr hDdir) hu (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    refine ⟨⟨u, humem⟩, ⟨fun d hd ↦ hu.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu.2 ?_⟩⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

private lemma isDirectedComplete_of_subset_baseLeLevelP1 {n₀ : ℕ}
    {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S))) :
    Order.IsDirectedComplete S := by
  have _ : Order.IsDirectedComplete (baseLeLevelP1 n₀) := isDirectedComplete_baseLeLevelP1 n₀
  have _ : Order.IsDirectedComplete ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S) :=
    isDirectedComplete_subtype_of_isClosed_scott hScl
  let e : ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S) ≃o S :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, hSsub x.2⟩, x.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact Order.IsDirectedComplete.of_orderIso e

private def openClosureGamma {U : Type*} [PartialOrder U] {V : Set U} (G : Gamma V) : Gamma U :=
  Closeds.closure (WithScott.ofScott ⁻¹'
    ((Subtype.val : V → U) '' (WithScott.toScott ⁻¹' (G : Set (WithScott V)))))

private lemma openClosureGamma_openRestGamma_le {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) (F : Gamma U) :
    openClosureGamma (openRestGamma hV F) ≤ F :=
  Closeds.closure_le.mpr (by rintro _ ⟨v, hvF, rfl⟩; exact hvF)

private lemma openClosureGamma_scottContinuous {U : Type*} [PartialOrder U]
    [Order.IsDirectedComplete U] {V : Set U} (hV : IsOpen[scott U univ] V) :
    ScottContinuous (openClosureGamma (U := U) (V := V)) := by
  intro 𝒟 _ _ S hSlub
  have hS : S = sSup 𝒟 := hSlub.unique (isLUB_sSup 𝒟)
  subst hS
  refine ⟨fun _ ⟨D, hD, hDeq⟩ ↦ hDeq ▸ Closeds.closure_le.mpr
    (subset_closure.trans' (preimage_mono (image_mono (le_sSup hD)))), fun B hB ↦ ?_⟩
  rw [openClosureGamma, Closeds.closure_le]
  rintro _ ⟨v, hv, rfl⟩
  change WithScott.toScott v ∈ ((sSup 𝒟 : Gamma V) : Set (WithScott V)) at hv
  rw [Closeds.coe_sSup] at hv
  by_contra hvnotB
  have hUopen : IsOpen[scott U univ] (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ := by
    let _ : TopologicalSpace U := scott U univ
    exact isOpen_compl_iff.mpr B.isClosed
  have hVopen : IsOpen (WithScott.ofScott ⁻¹'
      ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ)) := by
    change IsOpen[scott V univ]
      ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ)
    rw [isOpen_scott_subtype_iff_of_isOpen hV]
    have heq : (Subtype.val : V → U) ''
        ((Subtype.val : V → U) ⁻¹' (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ) =
        V ∩ (WithScott.toScott ⁻¹' (B : Set (WithScott U)))ᶜ := by
      ext x
      exact ⟨by rintro ⟨⟨y, hyV⟩, hyB, rfl⟩; exact ⟨hyV, hyB⟩,
        fun ⟨hxV, hxB⟩ ↦ ⟨⟨x, hxV⟩, hxB, rfl⟩⟩
    rw [heq]
    exact @IsOpen.inter U (scott U univ) _ _ hV hUopen
  obtain ⟨w', hw'notB, _, ⟨D, hD𝒟, rfl⟩, hwD⟩ := mem_closure_iff.mp hv _ hVopen hvnotB
  exact hw'notB (hB (mem_image_of_mem openClosureGamma hD𝒟)
    (subset_closure ⟨WithScott.ofScott w', hwD, rfl⟩))

/-! ### 2. Claim 4 and Subclaim 4.5 -/

/-- **Theorem 4.9 (Claim 4 & Subclaim 4.5)** (`arxiv:2609.39246`, lines 719–722, 979–983):
Given Subclaim 4.4, for any Scott-closed subset $S \subseteq B_{\le n_0}$, $\Sigma \Gamma S$ is
sober. -/
theorem quasiSober_gamma_subtype_of_subset_baseLeLevelP1_of_subclaim44
    {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    (hSubclaim44 :
      ∀ {S' : Set DcpoP1}, S' ⊆ baseLeLevelP1 n₀ →
        IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S')) →
        ∃ (k : ℕ) (δ : Delta) (r₀ : ℕ) (F_sharp U_sharp : Set (coreSet k δ r₀)),
          IsClosed (WithScott.ofScott ⁻¹' F_sharp) ∧
          IsOpen[scott (coreSet k δ r₀) univ] U_sharp ∧
          Nonempty (levelOpenUnionP1 n₀ S' ≃o (F_sharp ∩ U_sharp : Set (coreSet k δ r₀)))) :
    QuasiSober (WithScott (Gamma S)) := by
  have _ : Order.IsDirectedComplete (baseLeLevelP1 n₀) := isDirectedComplete_baseLeLevelP1 n₀
  have _ : Order.IsDirectedComplete S := isDirectedComplete_of_subset_baseLeLevelP1 hSsub hScl
  rw [quasiSober_withScott_iff_forall_isGreatest]
  intro 𝒜 h𝒜irr h𝒜cl
  obtain ⟨S₁, hS₁cl, 𝒜₁, h𝒜₁irr, h𝒜₁cl, h𝒜₁cov, h𝒜₁lift⟩ := reduce_to_union_support h𝒜irr h𝒜cl
  let S' : Set DcpoP1 := (Subtype.val : S → DcpoP1) '' S₁
  have hS'sub : S' ⊆ baseLeLevelP1 n₀ := by rintro _ ⟨s, _, rfl⟩; exact hSsub s.2
  have hS'cl :
      IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S')) := by
    let T₁ : Set ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S) :=
      {x | (⟨x.1.1, x.2⟩ : S) ∈ S₁}
    have hT₁cl : IsClosed (WithScott.ofScott ⁻¹' T₁) := by
      rw [isClosed_withScott_iff]
      refine ⟨fun a b hab ha ↦ (isClosed_withScott_iff.mp hS₁cl).1 hab ha, ?_⟩
      intro D hDne hDdir u hu hDT₁
      let D_S : Set S := {s : S | ∃ d ∈ D, s.1 = d.1.1}
      have hDSne : D_S.Nonempty := by
        obtain ⟨d₀, hd₀⟩ := hDne; exact ⟨⟨d₀.1.1, d₀.2⟩, d₀, hd₀, rfl⟩
      have hDSdir : DirectedOn (· ≤ ·) D_S := fun s₁ ⟨d₁, hd₁, hs₁⟩ s₂ ⟨d₂, hd₂, hs₂⟩ ↦ by
        obtain ⟨d₃, hd₃, h₁₃, h₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
        refine ⟨⟨d₃.1.1, d₃.2⟩, ⟨d₃, hd₃, rfl⟩, ?_, ?_⟩
        · change s₁.1 ≤ d₃.1.1; rw [hs₁]; exact h₁₃
        · change s₂.1 ≤ d₃.1.1; rw [hs₂]; exact h₂₃
      have hDSlub : IsLUB D_S ⟨u.1.1, u.2⟩ := by
        refine ⟨by rintro s ⟨d, hd, hs⟩; change s.1 ≤ u.1.1; rw [hs]; exact hu.1 hd, fun b hb ↦ ?_⟩
        have hub : ⟨⟨b.1, hSsub b.2⟩, b.2⟩ ∈ upperBounds D := fun d hd ↦
          hb (show (⟨d.1.1, d.2⟩ : S) ∈ D_S from ⟨d, hd, rfl⟩)
        exact hu.2 hub
      exact (isClosed_withScott_iff.mp hS₁cl).2 hDSne hDSdir hDSlub fun s ⟨d, hd, hs⟩ ↦
        (Subtype.ext hs : s = ⟨d.1.1, d.2⟩) ▸ hDT₁ hd
    have himg : (Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S' =
        (Subtype.val : ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S) →
          baseLeLevelP1 n₀) '' T₁ := by
      ext x
      refine ⟨?_, by rintro ⟨y, hyT₁, rfl⟩; exact ⟨⟨y.1.1, y.2⟩, hyT₁, rfl⟩⟩
      rintro ⟨s, hsS₁, hxeq⟩
      have hxs : x.1 ∈ S := hxeq ▸ s.2
      have hsub : (⟨x.1, hxs⟩ : S) = s := Subtype.ext hxeq.symm
      refine ⟨⟨x, hxs⟩, ?_, rfl⟩
      change (⟨x.1, hxs⟩ : S) ∈ S₁
      rw [hsub]
      exact hsS₁
    rw [himg]
    exact (isClosed_scott_subtype_iff_of_isClosed hScl T₁).mp hT₁cl
  have _ : Order.IsDirectedComplete S' := isDirectedComplete_of_subset_baseLeLevelP1 hS'sub hS'cl
  have hS'toS : ∀ y : S', y.1 ∈ S := by rintro ⟨_, s, _, rfl⟩; exact s.2
  let e₁ : S₁ ≃o S' :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hS'toS y⟩, by
        rcases y.2 with ⟨s, hs, hsy⟩
        exact (Subtype.ext hsy.symm : (⟨y.1, hS'toS y⟩ : S) = s) ▸ hs⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := Iff.rfl }
  let hGammaIso := mapGammaOfOrderIso e₁
  let phiG : WithScott (Gamma S₁) → WithScott (Gamma S') :=
    fun G ↦ WithScott.toScott (hGammaIso (WithScott.ofScott G))
  let invPhiG : WithScott (Gamma S') → WithScott (Gamma S₁) :=
    fun H ↦ WithScott.toScott (hGammaIso.symm (WithScott.ofScott H))
  have hphiG_cont : Continuous phiG :=
    continuous_toScott_of_scottContinuous (scottContinuous_of_orderIso hGammaIso)
  have hinvPhiG_cont : Continuous invPhiG :=
    continuous_toScott_of_scottContinuous (scottContinuous_of_orderIso hGammaIso.symm)
  have hphi_left : ∀ G, invPhiG (phiG G) = G := fun G ↦
    WithScott.ofScott.injective (hGammaIso.left_inv (WithScott.ofScott G))
  have hphi_right : ∀ H, phiG (invPhiG H) = H := fun H ↦
    WithScott.ofScott.injective (hGammaIso.right_inv (WithScott.ofScott H))
  let 𝒜' : Set (WithScott (Gamma S')) := phiG '' 𝒜₁
  have h𝒜'irr : IsIrreducible 𝒜' := h𝒜₁irr.image phiG hphiG_cont.continuousOn
  have h𝒜'cl : IsClosed 𝒜' := by
    have heq : 𝒜' = invPhiG ⁻¹' 𝒜₁ := by
      ext H
      refine ⟨?_, fun hH ↦ ⟨invPhiG H, hH, hphi_right H⟩⟩
      rintro ⟨G, hG, rfl⟩
      change invPhiG (phiG G) ∈ 𝒜₁
      rwa [hphi_left]
    rw [heq]
    exact h𝒜₁cl.preimage hinvPhiG_cont
  have h𝒜'cov : ∀ s : S', ∃ G ∈ 𝒜', s ∈ gCarrier (WithScott.ofScott G) := by
    intro s
    obtain ⟨G₁, hG₁𝒜₁, hsG₁⟩ := h𝒜₁cov (e₁.symm s)
    exact ⟨phiG G₁, ⟨G₁, hG₁𝒜₁, rfl⟩, ⟨e₁.symm s, hsG₁, e₁.apply_symm_apply s⟩⟩
  let YS' : Set S' := (Subtype.val : S' → DcpoP1) ⁻¹' levelOpenUnionP1 n₀ S'
  have hYS'open : IsOpen[scott S' univ] YS' := isOpen_scott_levelOpenUnionP1 hS'sub hS'cl
  have _ : Order.IsDirectedComplete YS' := isDirectedComplete_subtype_of_isOpen_scott hYS'open
  have hYS'dense : closure (WithScott.toScott '' YS') = univ :=
    closure_levelOpenUnionP1_eq_univ hS'sub hS'cl
  obtain ⟨k, δ, r₀, F_sharp, U_sharp, hFcl, hUopen, ⟨eY_raw⟩⟩ :=
    hSubclaim44 hS'sub hS'cl
  have hYS'_sub : levelOpenUnionP1 n₀ S' ⊆ S' := fun _ hx ↦ by
    obtain ⟨_, _, hxpiece⟩ := mem_levelOpenUnionP1_iff.mp hx
    exact (mem_levelOpenPieceP1_iff.mp hxpiece).1.1
  let eYS' : YS' ≃o levelOpenUnionP1 n₀ S' :=
    { toFun := fun y ↦ ⟨y.1.1, y.2⟩
      invFun := fun y ↦ ⟨⟨y.1, hYS'_sub y.2⟩, y.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hQS_YS' : QuasiSober (WithScott (Gamma YS')) :=
    (quasiSober_gamma_iff_of_orderIso (eYS'.trans eY_raw)).mpr
      (quasiSober_gamma_inter hFcl hUopen (quasiSober_gamma_coreSet k δ r₀))
  let r : WithScott (Gamma S') → WithScott (Gamma YS') :=
    fun R ↦ WithScott.toScott (openRestGamma hYS'open (WithScott.ofScott R))
  let e : WithScott (Gamma YS') → WithScott (Gamma S') :=
    fun K ↦ WithScott.toScott (openClosureGamma (WithScott.ofScott K))
  have hr_cont : Continuous r :=
    continuous_toScott_of_scottContinuous (openRestGamma_scottContinuous hYS'open)
  have he_cont : Continuous e :=
    continuous_toScott_of_scottContinuous (openClosureGamma_scottContinuous hYS'open)
  let ℬ : Set (WithScott (Gamma YS')) := closure (r '' 𝒜')
  obtain ⟨Ystar, hYstarMem, hYstarTop⟩ :=
    (quasiSober_withScott_iff_forall_isGreatest.mp hQS_YS') ℬ
      (h𝒜'irr.image r hr_cont.continuousOn).closure isClosed_closure
  have hYstar_eq_top : WithScott.ofScott Ystar = (⊤ : Gamma YS') := by
    apply le_antisymm le_top
    intro y _
    obtain ⟨G, hG𝒜', hyG⟩ := h𝒜'cov (WithScott.ofScott y).1
    exact hYstarTop (subset_closure ⟨G, hG𝒜', rfl⟩) hyG
  have hℬsub : ℬ ⊆ e ⁻¹' 𝒜' := closure_minimal
    (by rintro _ ⟨R, hR𝒜', rfl⟩
        exact (IsScott.isLowerSet_of_isClosed h𝒜'cl)
          (openClosureGamma_openRestGamma_le hYS'open (WithScott.ofScott R)) hR𝒜')
    (h𝒜'cl.preimage he_cont)
  have heYstar_mem : e Ystar ∈ 𝒜' := hℬsub hYstarMem
  have heTop_eq : openClosureGamma (⊤ : Gamma YS') = (⊤ : Gamma S') := by
    apply le_antisymm le_top
    have himg : WithScott.ofScott ⁻¹'
        ((Subtype.val : YS' → S') ''
          (WithScott.toScott ⁻¹' ((⊤ : Gamma YS') : Set (WithScott YS')))) =
        WithScott.toScott '' YS' := by
      ext x
      simp only [Closeds.coe_top, preimage_univ, image_univ, Subtype.range_val_subtype,
        mem_preimage, mem_image]
      exact ⟨fun hx ↦ ⟨WithScott.ofScott x, hx, rfl⟩,
        fun ⟨y, hy, hyx⟩ ↦ (congrArg WithScott.ofScott hyx : y = WithScott.ofScott x) ▸ hy⟩
    change (univ : Set (WithScott S')) ⊆ closure (WithScott.ofScott ⁻¹' _)
    rw [himg, hYS'dense]
  have htop𝒜' : WithScott.toScott (⊤ : Gamma S') ∈ 𝒜' := by
    have h1 : e Ystar = WithScott.toScott (⊤ : Gamma S') := by
      change WithScott.toScott (openClosureGamma (WithScott.ofScott Ystar)) = _
      rw [hYstar_eq_top, heTop_eq]
    rwa [← h1]
  obtain ⟨G₁top, hG₁topMem, hG₁topEq⟩ := htop𝒜'
  refine h𝒜₁lift G₁top ⟨hG₁topMem, fun G _ ↦ ?_⟩
  have hle : hGammaIso (WithScott.ofScott G) ≤ hGammaIso (WithScott.ofScott G₁top) := by
    have h1 : WithScott.ofScott (phiG G₁top) = hGammaIso (WithScott.ofScott G₁top) := rfl
    rw [← h1, hG₁topEq]
    exact le_top
  exact hGammaIso.map_rel_iff.mp hle

/-! ### 3. Theorem 4.9 Claims 1–3 and 5 -/

private lemma claim1_p1_nonPrincipalSups_and_open {U : Set DcpoP1}
    (hUcl : IsClosed (WithScott.ofScott ⁻¹' U)) (hUnotTop : DcpoP1.top ∉ U) :
    have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
    let V_U : Set U := (Subtype.val : U → DcpoP1) ⁻¹' Set.range DcpoP1.base
    IsOpen[scott U univ] V_U ∧ nonPrincipalSups U ⊆ V_U := by
  have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
  let V_U : Set U := (Subtype.val : U → DcpoP1) ⁻¹' Set.range DcpoP1.base
  refine ⟨?_, ?_⟩
  · rw [isOpen_scott_iff]
    refine ⟨?_, ?_⟩
    · rintro x y hxy ⟨b, hbx⟩
      have hle : DcpoP1.base b ≤ y.1 := hbx ▸ hxy
      cases hy : y.1 with
      | base b' => exact ⟨b', hy.symm⟩
      | chain h r => rw [hy] at hle; exact absurd hle (DcpoP1.not_base_le_chain b h r)
      | top => exact absurd (hy ▸ y.2) hUnotTop
    · intro D hDne hDdir u hu huV
      by_contra hdisj
      rw [Set.not_nonempty_iff_eq_empty] at hdisj
      let D' : Set DcpoP1 := (Subtype.val : U → DcpoP1) '' D
      have hu' : IsLUB D' u.1 := (isLUB_subtype_of_isClosed_scott hUcl hDne hDdir).mp hu
      have hD'no_base : ∀ x ∈ D', x ∉ Set.range DcpoP1.base := by
        rintro _ ⟨d, hdD, rfl⟩ hdBase
        have hmem : d ∈ D ∩ V_U := ⟨hdD, hdBase⟩
        rw [hdisj] at hmem
        exact hmem
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, hgD', hgmax⟩
        exact hD'no_base g hgD' ((hu'.unique ⟨hgmax, fun _ hb ↦ hb hgD'⟩) ▸ huV)
      rcases directedOn_no_greatest_p1 (hDne.image _) (directedOn_image.mpr hDdir) hD'nog with
        ⟨_, _, _, ⟨b₀, hb₀⟩, _, hD'eq, _, _⟩ | ⟨_, _, _, htop_lub, _⟩
      · have hb₀D' : DcpoP1.base b₀ ∈ D' := by
          change DcpoP1.base b₀ ∈ (Subtype.val : U → DcpoP1) '' D
          rw [hD'eq]
          exact mem_image_of_mem DcpoP1.base hb₀
        exact hD'no_base (DcpoP1.base b₀) hb₀D' ⟨b₀, rfl⟩
      · rcases huV with ⟨_, hb⟩
        rw [hu'.unique htop_lub] at hb
        cases hb
  · intro u huN
    rw [mem_nonPrincipalSups_iff] at huN
    obtain ⟨D, hDne, hDdir, hu, hunotD⟩ := huN
    let D' : Set DcpoP1 := (Subtype.val : U → DcpoP1) '' D
    have hu' : IsLUB D' u.1 := (isLUB_subtype_of_isClosed_scott hUcl hDne hDdir).mp hu
    have hD'nog : ¬ ∃ g, IsGreatest D' g := by
      rintro ⟨_, ⟨d, hdD, rfl⟩, hgmax⟩
      exact hunotD ((Subtype.ext (hu'.unique ⟨hgmax, fun _ hb ↦ hb ⟨d, hdD, rfl⟩⟩) : u = d) ▸ hdD)
    rcases directedOn_no_greatest_p1 (hDne.image _) (directedOn_image.mpr hDdir) hD'nog with
      ⟨_, m, n, _, _, _, _, hblub⟩ | ⟨_, _, _, htop_lub, _⟩
    · exact ⟨BaseB.topAt m n, (hu'.unique hblub).symm⟩
    · exact absurd (hu'.unique htop_lub ▸ u.2) hUnotTop

private lemma claim2_p1_bddAbove_level {U : Set DcpoP1}
    (hUcl : IsClosed (WithScott.ofScott ⁻¹' U)) (hUnotTop : DcpoP1.top ∉ U) :
    ∃ n₀ : ℕ, ∀ m k : ℕ, DcpoP1.base (BaseB.topAt m k) ∈ U → k ≤ n₀ := by
  classical
  by_contra! hunb
  let f : ℕ → ℕ := fun k ↦
    if hk : ∃ m : ℕ, DcpoP1.base (BaseB.topAt m k) ∈ U then Classical.choose hk else 0
  have hchainU : ∀ r : ℕ, DcpoP1.chain f r ∈ U := by
    intro r
    obtain ⟨m, k, hmU, hrk⟩ := hunb r
    have hk : ∃ m' : ℕ, DcpoP1.base (BaseB.topAt m' k) ∈ U := ⟨m, hmU⟩
    have hfkU : DcpoP1.base (BaseB.topAt (f k) k) ∈ U := by
      dsimp only [f]; split_ifs; exact Classical.choose_spec hk
    exact (isClosed_withScott_iff.mp hUcl).1
      ((DcpoP1.chain_le_base_iff f r _).mpr ⟨k, hrk.le, rfl⟩) hfkU
  let Df : Set DcpoP1 := Set.range (DcpoP1.chain f)
  have hDfne : Df.Nonempty := ⟨DcpoP1.chain f 0, 0, rfl⟩
  have hDfdir : DirectedOn (· ≤ ·) Df := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
    exact ⟨DcpoP1.chain f (max r₁ r₂), ⟨max r₁ r₂, rfl⟩,
      ⟨rfl, le_max_left r₁ r₂⟩, ⟨rfl, le_max_right r₁ r₂⟩⟩
  have hDflub : IsLUB Df DcpoP1.top := by
    refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
    cases b with
    | top => exact le_rfl
    | chain g p => have hkp : p + 1 ≤ p := (hb ⟨p + 1, rfl⟩).2; omega
    | base b₀ =>
      obtain ⟨m₁, _, rfl⟩ := (DcpoP1.chain_le_base_iff f 0 b₀).mp (hb ⟨0, rfl⟩)
      obtain ⟨m₂, _, heq⟩ := (DcpoP1.chain_le_base_iff f (m₁ + 1) _).mp (hb ⟨m₁ + 1, rfl⟩)
      have hm12 := (BaseB.topAt_inj.mp heq).2
      omega
  exact hUnotTop ((isClosed_withScott_iff.mp hUcl).2 hDfne
    hDfdir hDflub (by rintro _ ⟨r, rfl⟩; exact hchainU r))

private lemma claim3_p1_level_nonPrincipalSups_and_open {U : Set DcpoP1}
    (hUcl : IsClosed (WithScott.ofScott ⁻¹' U))
    {n₀ : ℕ} (hn₀ : ∀ m k : ℕ, DcpoP1.base (BaseB.topAt m k) ∈ U → k ≤ n₀) :
    have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
    let V_U : Set U := (Subtype.val : U → DcpoP1) ⁻¹' Set.range DcpoP1.base
    have hVU_open : IsOpen[scott U univ] V_U := by
      have hnt : DcpoP1.top ∉ U := fun ht ↦ by
        have := hn₀ 0 (n₀ + 1) ((isClosed_withScott_iff.mp hUcl).1 le_top ht)
        omega
      exact (claim1_p1_nonPrincipalSups_and_open hUcl hnt).1
    have _ : Order.IsDirectedComplete V_U := isDirectedComplete_subtype_of_isOpen_scott hVU_open
    let V₀_V : Set V_U :=
      (Subtype.val : V_U → U) ⁻¹' ((Subtype.val : U → DcpoP1) ⁻¹' baseLeLevelP1 n₀)
    IsOpen[scott V_U univ] V₀_V ∧ nonPrincipalSups V_U ⊆ V₀_V := by
  have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
  let V_U : Set U := (Subtype.val : U → DcpoP1) ⁻¹' Set.range DcpoP1.base
  have hnt : DcpoP1.top ∉ U := fun ht ↦ by
    have := hn₀ 0 (n₀ + 1) ((isClosed_withScott_iff.mp hUcl).1 le_top ht)
    omega
  have hVU_open : IsOpen[scott U univ] V_U := (claim1_p1_nonPrincipalSups_and_open hUcl hnt).1
  have _ : Order.IsDirectedComplete V_U := isDirectedComplete_subtype_of_isOpen_scott hVU_open
  let V₀_V : Set V_U :=
    (Subtype.val : V_U → U) ⁻¹' ((Subtype.val : U → DcpoP1) ⁻¹' baseLeLevelP1 n₀)
  refine ⟨?_, ?_⟩
  · rw [isOpen_scott_iff]
    refine ⟨?_, ?_⟩
    · intro v₁ v₂ h₁₂ hv₁
      obtain ⟨b₁, hb₁, hv₁eq⟩ := mem_baseLeLevelP1_iff.mp hv₁
      obtain ⟨b₂, hv₂eq⟩ := v₂.2
      have hb₁₂ : b₁ ≤ b₂ := by rw [← DcpoP1.base_le_base_iff, ← hv₁eq, hv₂eq]; exact h₁₂
      by_cases hb₂ : b₂.snd ≤ n₀
      · exact mem_baseLeLevelP1_iff.mpr ⟨b₂, hb₂, hv₂eq.symm⟩
      · exfalso
        have hvtop : b₂.val = .top := by
          by_contra hne
          have hsnd := (BaseB.le_of_val_ne_top hb₁₂ hne).2.1
          omega
        have hb₂top : b₂ = BaseB.topAt b₂.fst b₂.snd := by
          rcases b₂ with ⟨m₂, k₂, val₂⟩; simp only at hvtop; subst hvtop; rfl
        have := hn₀ b₂.fst b₂.snd (by rw [← hb₂top, hv₂eq]; exact v₂.1.2)
        omega
    · intro D hDne _ u hu huV₀
      obtain ⟨d₀, hd₀⟩ := hDne
      obtain ⟨bu, hbu, hueq⟩ := mem_baseLeLevelP1_iff.mp huV₀
      obtain ⟨bd₀, hd₀eq⟩ := d₀.2
      have hle : bd₀ ≤ bu := by
        rw [← DcpoP1.base_le_base_iff, hd₀eq]
        exact hueq ▸ (hu.1 hd₀)
      exact ⟨d₀, hd₀,
        mem_baseLeLevelP1_iff.mpr ⟨bd₀, (BaseB.snd_le_of_le hle).trans hbu, hd₀eq.symm⟩⟩
  · intro u huN
    rw [mem_nonPrincipalSups_iff] at huN
    obtain ⟨D, hDne, hDdir, hu, hunotD⟩ := huN
    let D_U : Set U := (Subtype.val : V_U → U) '' D
    let D' : Set DcpoP1 := (Subtype.val : U → DcpoP1) '' D_U
    have hu' : IsLUB D' u.1.1 :=
      (isLUB_subtype_of_isClosed_scott hUcl (hDne.image _) (directedOn_image.mpr hDdir)).mp
        ((isLUB_subtype_of_isOpen_scott hVU_open hDne hDdir).mp hu)
    have hD'nog : ¬ ∃ g, IsGreatest D' g := by
      rintro ⟨_, ⟨_, ⟨d, hdD, rfl⟩, rfl⟩, hgmax⟩
      exact hunotD ((Subtype.ext (Subtype.ext
        (hu'.unique ⟨hgmax, fun _ hb ↦ hb ⟨d.1, ⟨d, hdD, rfl⟩, rfl⟩⟩)) : u = d) ▸ hdD)
    rcases directedOn_no_greatest_p1 ((hDne.image _).image _)
        (directedOn_image.mpr (directedOn_image.mpr hDdir)) hD'nog with
      ⟨_, m, k, _, _, _, _, hblub⟩ | ⟨_, _, _, htop_lub, _⟩
    · have hueq : u.1.1 = DcpoP1.base (BaseB.topAt m k) := hu'.unique hblub
      exact mem_baseLeLevelP1_iff.mpr ⟨BaseB.topAt m k, hn₀ m k (hueq ▸ u.1.2), hueq⟩
    · exact absurd (hu'.unique htop_lub ▸ u.1.2) hnt

/-- **Theorem 4.9** (`arxiv:2609.39246`, lines 648–722, 979–993): Given Subclaim 4.4, the Scott
space $\Sigma \Gamma P_1$ of the complete lattice of Scott-closed subsets of $P_1$ is sober. -/
theorem quasiSober_gamma_dcpoP1_of_subclaim44
    (hSubclaim44 :
      ∀ {n₀ : ℕ} {S : Set DcpoP1}, S ⊆ baseLeLevelP1 n₀ →
        IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)) →
        ∃ (k : ℕ) (δ : Delta) (r₀ : ℕ) (F_sharp U_sharp : Set (coreSet k δ r₀)),
          IsClosed (WithScott.ofScott ⁻¹' F_sharp) ∧
          IsOpen[scott (coreSet k δ r₀) univ] U_sharp ∧
          Nonempty (levelOpenUnionP1 n₀ S ≃o (F_sharp ∩ U_sharp : Set (coreSet k δ r₀)))) :
    QuasiSober (WithScott (Gamma DcpoP1)) := by
  rw [quasiSober_withScott_iff_forall_isGreatest]
  intro ℱ hℱirr hℱcl
  let U : Set DcpoP1 := ⋃ F ∈ ℱ, gCarrier (WithScott.ofScott F)
  let xi : WithScott DcpoP1 → WithScott (Gamma DcpoP1) :=
    fun x ↦ WithScott.toScott (downG (WithScott.ofScott x))
  have hxicont : Continuous xi := continuous_toScott_of_scottContinuous
    fun D hDne hDdir u hu ↦ ⟨by rintro _ ⟨d, hd, rfl⟩; exact downG_mono (hu.1 hd), fun B hB ↦
      downG_le_iff.mpr (gCarrier_dirSupClosed B hDne hDdir hu fun d hdD ↦
        downG_le_iff.mp (hB (mem_image_of_mem downG hdD)))⟩
  have hUeq : WithScott.ofScott ⁻¹' U = xi ⁻¹' ℱ := by
    ext x
    simp only [U, xi, gCarrier_def, mem_preimage, mem_iUnion, exists_prop]
    exact ⟨fun ⟨F, hFℱ, hxF⟩ ↦ (IsScott.isLowerSet_of_isClosed hℱcl) (downG_le_iff.mpr hxF) hFℱ,
      fun hxℱ ↦ ⟨xi x, hxℱ, downG_le_iff.mp le_rfl⟩⟩
  have hUcl : IsClosed (WithScott.ofScott ⁻¹' U) := hUeq ▸ hℱcl.preimage hxicont
  by_cases hUempty : U = ∅
  · obtain ⟨F₀, hF₀ℱ⟩ := hℱirr.nonempty
    have hbot_eq : WithScott.toScott (⊥ : Gamma DcpoP1) ∈ ℱ := by
      have hF₀bot : WithScott.ofScott F₀ = (⊥ : Gamma DcpoP1) := by
        apply le_antisymm _ bot_le
        intro x hxF₀
        have hxU : WithScott.ofScott x ∈ U := mem_biUnion hF₀ℱ hxF₀
        rw [hUempty] at hxU
        exact False.elim hxU
      rwa [← hF₀bot, WithScott.toScott_ofScott]
    refine ⟨WithScott.toScott (⊥ : Gamma DcpoP1), hbot_eq, fun F hFℱ x hxF ↦ ?_⟩
    have hxU : WithScott.ofScott x ∈ U := mem_biUnion hFℱ hxF
    rw [hUempty] at hxU
    exact False.elim hxU
  · by_cases hUtop : DcpoP1.top ∈ U
    · obtain ⟨F₀, hF₀ℱ, htopF₀⟩ := mem_iUnion₂.mp hUtop
      have hF₀top : WithScott.ofScott F₀ = (⊤ : Gamma DcpoP1) :=
        le_antisymm le_top fun _ _ ↦ gCarrier_isLowerSet (WithScott.ofScott F₀) le_top htopF₀
      have htop_mem : WithScott.toScott (⊤ : Gamma DcpoP1) ∈ ℱ := by
        rwa [← hF₀top, WithScott.toScott_ofScott]
      exact ⟨WithScott.toScott (⊤ : Gamma DcpoP1), htop_mem,
        fun F _ ↦ (le_top : WithScott.ofScott F ≤ (⊤ : Gamma DcpoP1))⟩
    · have _ : Order.IsDirectedComplete U := isDirectedComplete_subtype_of_isClosed_scott hUcl
      let V_U : Set U := (Subtype.val : U → DcpoP1) ⁻¹' Set.range DcpoP1.base
      obtain ⟨hVU_open, hNU⟩ := claim1_p1_nonPrincipalSups_and_open hUcl hUtop
      have _ : Order.IsDirectedComplete V_U := isDirectedComplete_subtype_of_isOpen_scott hVU_open
      obtain ⟨n₀, hn₀⟩ := claim2_p1_bddAbove_level hUcl hUtop
      let V₀_V : Set V_U :=
        (Subtype.val : V_U → U) ⁻¹' ((Subtype.val : U → DcpoP1) ⁻¹' baseLeLevelP1 n₀)
      obtain ⟨hV₀_open, hNV⟩ := claim3_p1_level_nonPrincipalSups_and_open hUcl hn₀
      let S : Set DcpoP1 := (fun v : V₀_V ↦ v.1.1.1) '' univ
      have hSsub : S ⊆ baseLeLevelP1 n₀ := by rintro _ ⟨v, _, rfl⟩; exact v.2
      have hScl :
          IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)) := by
        have heq : (Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S =
            (Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' U := by
          ext x
          refine ⟨?_, fun hxU ↦ ?_⟩
          · rintro ⟨v, _, hxeq⟩; change x.1 ∈ U; rw [← hxeq]; exact v.1.1.2
          · obtain ⟨b, _, hbx⟩ := mem_baseLeLevelP1_iff.mp x.2
            exact ⟨⟨⟨⟨x.1, hxU⟩, ⟨b, hbx.symm⟩⟩, x.2⟩, trivial, rfl⟩
        rw [heq, isClosed_withScott_iff]
        refine ⟨fun a b hab haU ↦ (isClosed_withScott_iff.mp hUcl).1 hab haU, ?_⟩
        intro D hDne hDdir u hu hDU
        have hu' : IsLUB ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) '' D) u.1 := by
          obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
            (directedOn_image.mpr hDdir)
          have hvmem : v ∈ baseLeLevelP1 n₀ :=
            directedSupClosed_baseLeLevel (hDne.image Subtype.val)
              (directedOn_image.mpr hDdir) hv (by rintro _ ⟨d, _, rfl⟩; exact d.2)
          have huv : u = ⟨v, hvmem⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
            fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
          simpa [huv] using hv
        exact (isClosed_withScott_iff.mp hUcl).2 (hDne.image Subtype.val)
          (directedOn_image.mpr hDdir) hu' (by rintro _ ⟨d, hd, rfl⟩; exact hDU hd)
      have hStoU : ∀ s : S, s.1 ∈ U := by rintro ⟨_, v, _, rfl⟩; exact v.1.1.2
      have hStoV : ∀ s : S, s.1 ∈ Set.range DcpoP1.base := by rintro ⟨_, v, _, rfl⟩; exact v.1.2
      let eV₀S : V₀_V ≃o S :=
        { toFun := fun v ↦ ⟨v.1.1.1, ⟨v, trivial, rfl⟩⟩
          invFun := fun s ↦ ⟨⟨⟨s.1, hStoU s⟩, hStoV s⟩, hSsub s.2⟩
          left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := Iff.rfl }
      have hQS_U : QuasiSober (WithScott (Gamma U)) :=
        (quasiSober_gamma_iff_of_nonPrincipalSups_subset hVU_open hNU).mpr
          ((quasiSober_gamma_iff_of_nonPrincipalSups_subset hV₀_open hNV).mpr
            ((quasiSober_gamma_iff_of_orderIso eV₀S).mpr
              (quasiSober_gamma_subtype_of_subset_baseLeLevelP1_of_subclaim44
                hSsub hScl hSubclaim44)))
      let extU : WithScott (Gamma U) → WithScott (Gamma DcpoP1) :=
        fun G ↦ WithScott.toScott (extClosed hUcl (WithScott.ofScott G))
      let restU : WithScott (Gamma DcpoP1) → WithScott (Gamma U) :=
        fun F ↦ WithScott.toScott (restClosed hUcl (WithScott.ofScott F))
      have hextU_cont : Continuous extU :=
        continuous_toScott_of_scottContinuous (extClosed_scottContinuous hUcl)
      have hrestU_extU : ∀ G, restU (extU G) = G := fun G ↦
        congrArg WithScott.toScott (restClosed_extClosed hUcl (WithScott.ofScott G))
      let ℱU : Set (WithScott (Gamma U)) := extU ⁻¹' ℱ
      have hextU_img : extU '' ℱU = ℱ := by
        ext F
        refine ⟨by rintro ⟨G, hGℱU, rfl⟩; exact hGℱU, fun hFℱ ↦ ?_⟩
        have heq : extU (restU F) = F := WithScott.ofScott.injective
          (extClosed_restClosed_of_le hUcl fun x hxF ↦ mem_biUnion hFℱ hxF)
        refine ⟨restU F, ?_, heq⟩
        change extU (restU F) ∈ ℱ
        rwa [heq]
      have hℱU_irr : IsIrreducible ℱU := by
        refine ⟨?_, ?_⟩
        · obtain ⟨F₀, hF₀⟩ := hℱirr.nonempty
          rw [← hextU_img] at hF₀
          obtain ⟨G₀, hG₀, _⟩ := hF₀
          exact ⟨G₀, hG₀⟩
        · intro A B hAopen hBopen ⟨G₁, hG₁ℱU, hG₁A⟩ ⟨G₂, hG₂ℱU, hG₂B⟩
          have hclosed : ∀ ℬ : Set (WithScott (Gamma U)), IsClosed ℬ → IsClosed (extU '' ℬ) := by
            intro ℬ hℬcl
            rw [isClosed_withScott_iff]
            refine ⟨?_, ?_⟩
            · rintro _ F hFle ⟨G, hGℬ, rfl⟩
              have hFU : gCarrier (WithScott.ofScott F) ⊆ U := by
                intro x hxF
                obtain ⟨u, _, hux⟩ := hFle hxF
                have hux' : u.1 = x := congrArg WithScott.ofScott hux
                exact hux' ▸ u.2
              have heq : extU (restU F) = F :=
                WithScott.ofScott.injective (extClosed_restClosed_of_le hUcl hFU)
              refine ⟨restU F, (IsScott.isLowerSet_of_isClosed hℬcl) ?_ hGℬ, heq⟩
              intro x hxF
              obtain ⟨u, huG, humeq⟩ := hFle hxF
              change x ∈ ((WithScott.ofScott G : Gamma U) : Set (WithScott U))
              rw [← WithScott.toScott_ofScott x, ← (Subtype.ext humeq : u = WithScott.ofScott x)]
              exact huG
            · intro 𝒞 h𝒞ne h𝒞dir T hTlub h𝒞sub
              have hT : T = WithScott.toScott (sSup (WithScott.ofScott '' 𝒞)) :=
                hTlub.unique ⟨fun D hD ↦ le_sSup (α := Gamma DcpoP1) ⟨D, hD, rfl⟩,
                  fun B hB ↦ sSup_le (α := Gamma DcpoP1) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
              subst hT
              have himg_ne : (restU '' 𝒞).Nonempty := h𝒞ne.image restU
              have himg_dir : DirectedOn (· ≤ ·) (restU '' 𝒞) := by
                rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
                obtain ⟨F₃, hF₃, h₁, h₂⟩ := h𝒞dir F₁ hF₁ F₂ hF₂
                exact ⟨restU F₃, ⟨F₃, hF₃, rfl⟩, fun x hx ↦ h₁ hx, fun x hx ↦ h₂ hx⟩
              let M : WithScott (Gamma U) :=
                WithScott.toScott (sSup (WithScott.ofScott '' (restU '' 𝒞)))
              have hMlub : IsLUB (restU '' 𝒞) M :=
                ⟨fun D hD ↦ le_sSup (α := Gamma U) ⟨D, hD, rfl⟩,
                  fun B hB ↦ sSup_le (α := Gamma U) (by rintro _ ⟨D, hD, rfl⟩; exact hB hD)⟩
              have hMℬ : M ∈ ℬ := (isClosed_withScott_iff.mp hℬcl).2 himg_ne himg_dir hMlub
                (by rintro _ ⟨F, hF𝒞, rfl⟩
                    obtain ⟨G, hGℬ, rfl⟩ := h𝒞sub hF𝒞
                    have hG' : restU (extU G) ∈ ℬ := by rwa [hrestU_extU]
                    exact hG')
              have heqC : extU '' (restU '' 𝒞) = 𝒞 := by
                ext F
                refine ⟨by rintro ⟨_, ⟨F', hF'𝒞, rfl⟩, rfl⟩
                           obtain ⟨G, _, rfl⟩ := h𝒞sub hF'𝒞
                           simpa [hrestU_extU] using hF'𝒞,
                        fun hF𝒞 ↦ by obtain ⟨G, hGℬ, rfl⟩ := h𝒞sub hF𝒞
                                     exact ⟨G, ⟨extU G, hF𝒞, hrestU_extU G⟩, rfl⟩⟩
              have hLUB := ((IsScott.scottContinuousOn_iff_continuous (D := univ)
                (fun _ _ _ ↦ trivial)).mpr hextU_cont) trivial himg_ne himg_dir hMlub
              rw [heqC] at hLUB
              exact ⟨M, hMℬ, hLUB.unique hTlub⟩
          let A' : Set (WithScott (Gamma DcpoP1)) := (extU '' Aᶜ)ᶜ
          let B' : Set (WithScott (Gamma DcpoP1)) := (extU '' Bᶜ)ᶜ
          have hmemA' : ∀ G, extU G ∈ A' ↔ G ∈ A := fun G ↦
            ⟨fun h ↦ by by_contra hGA; exact h ⟨G, hGA, rfl⟩,
             fun hGA ⟨G', hG'A, heq⟩ ↦ hG'A (Function.LeftInverse.injective hrestU_extU heq ▸ hGA)⟩
          have hmemB' : ∀ G, extU G ∈ B' ↔ G ∈ B := fun G ↦
            ⟨fun h ↦ by by_contra hGB; exact h ⟨G, hGB, rfl⟩,
             fun hGB ⟨G', hG'B, heq⟩ ↦ hG'B (Function.LeftInverse.injective hrestU_extU heq ▸ hGB)⟩
          obtain ⟨F, hFℱ, hFA', hFB'⟩ := hℱirr.isPreirreducible A' B'
            (hclosed Aᶜ hAopen.isClosed_compl).isOpen_compl
            (hclosed Bᶜ hBopen.isClosed_compl).isOpen_compl
            ⟨extU G₁, hG₁ℱU, (hmemA' G₁).mpr hG₁A⟩ ⟨extU G₂, hG₂ℱU, (hmemB' G₂).mpr hG₂B⟩
          rw [← hextU_img] at hFℱ
          obtain ⟨G, hGℱU, rfl⟩ := hFℱ
          exact ⟨G, hGℱU, (hmemA' G).mp hFA', (hmemB' G).mp hFB'⟩
      obtain ⟨Gstar, hGstarMem, hGstarTop⟩ :=
        (quasiSober_withScott_iff_forall_isGreatest.mp hQS_U) ℱU hℱU_irr (hℱcl.preimage hextU_cont)
      refine ⟨extU Gstar, hGstarMem, fun F hFℱ ↦ ?_⟩
      obtain ⟨G, hGℱU, rfl⟩ := hextU_img ▸ hFℱ
      exact (extClosed_scottContinuous hUcl).monotone (hGstarTop hGℱU)

/-! ### 4. Unconditional Theorem 4.9, Lemma 4.10, Theorem 4.11, and Co-frame Counterexample -/

/-- **Theorem 4.9** (`arxiv:2609.39246`, line 648): The Scott space $\Sigma \Gamma P_1$ of the
complete lattice of Scott-closed subsets of $P_1$ is sober. -/
theorem quasiSober_gamma_dcpoP1 : QuasiSober (WithScott (Gamma DcpoP1)) :=
  quasiSober_gamma_dcpoP1_of_subclaim44 fun hSsub hScl ↦
    ⟨refK₀, refDelta₀, refR₀, exists_locallyClosed_coreSet_orderIso_levelOpenUnionP1 hSsub hScl⟩

/-- **Lemma 4.10** (`arxiv:2609.39246`, line 996): For every $n \in \mathbb{N}$ and Scott-closed
subset $W \subseteq B_{\le n}$, the Scott space $\Sigma \Gamma W$ is sober. -/
theorem quasiSober_gamma_subtype_leLevel {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (hWcl : IsClosed (WithScott.ofScott ⁻¹' W)) :
    QuasiSober (WithScott (Gamma W)) :=
  quasiSober_gamma_subtype_leLevel_of_p1Sober quasiSober_gamma_dcpoP1 hWsub hWcl

/-- **Theorem 4.11** (`arxiv:2609.39246`, line 1056): The Scott space $\Sigma \Gamma P_2$ of the
complete lattice of Scott-closed subsets of $P_2$ is sober. -/
theorem quasiSober_gamma_dcpoP2 : QuasiSober (WithScott (Gamma DcpoP2)) :=
  quasiSober_gamma_dcpoP2_of_p1Sober quasiSober_gamma_dcpoP1

/-- **Main Counterexample Theorem** (`arxiv:2609.39246`, lines 192–197): There exist complete
lattices $A$ and $B$ that are co-frames whose Scott topologies $\Sigma A$ and $\Sigma B$ are sober,
while the Scott topology $\Sigma(A \times B)$ on their product is not sober. -/
theorem exists_coframe_quasiSober_not_prod_quasiSober :
    ∃ (A B : Type) (_ : Order.Coframe A) (_ : Order.Coframe B),
      QuasiSober (WithScott A) ∧ QuasiSober (WithScott B) ∧
        ¬ QuasiSober (WithScott (A × B)) :=
  ⟨Gamma DcpoP1, Gamma DcpoP2, inferInstance, inferInstance,
    quasiSober_gamma_dcpoP1, quasiSober_gamma_dcpoP2, not_quasiSober_withScott_prod_gamma⟩

end Papers.arxiv_2609_39246
