module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.FactorP1Decomposition

import Mathlib.Basic.Countable.Basic

/-!
# Core-Tree Embedding for $Y = \bigcup_{k=0}^{n_0} O_k$ (Theorem 4.9, Subclaim 4.4)

This module formalizes Subclaim 4.4 (Facts 1–5) in the proof of Theorem 4.9 of Zhengmao He,
"The product of two Scott sober complete lattices is not always Scott sober" (`arXiv:2609.39246`):

- **Fact 1** (`exists_isClosed_isOpen_levelOpenBase`): for each $0 \le k \le n_0$, the preimage of
  $O_k$ in $L_k$ is the intersection of a Scott-closed subset and a Scott-open subset of $L_k$.
- **Fact 2** (`compOrderIso`): each tree component $C_{k,\delta,r} \subseteq L_k$ is
  order-isomorphic to $C_0 = \mathrm{coreSet}\, 0\, (0, 1)\, 0$, and each isolated column
  $I_{k,m} \subseteq L_k$ is order-isomorphic to the root slice $H_0 \subseteq C_0$.
- **Fact 3** (`isOpen_scott_coreChild`): each child subtree $Q_j \subseteq C_0$ is Scott-open in
  $C_0$, and distinct child subtrees are order-incomparable.
- **Facts 4 & 5** (`exists_locallyClosed_coreSet_orderIso_levelOpenUnionP1`): the dense Scott-open
  union $Y = \bigcup_{k=0}^{n_0} O_k$ is order-isomorphic to $F^\sharp \cap U^\sharp$ for some
  Scott-closed $F^\sharp \in \Gamma C_0$ and Scott-open $U^\sharp \in \sigma(C_0)$.

## Main declarations

- `Papers.arxiv_2609_39246.refK₀`, `Papers.arxiv_2609_39246.refDelta₀`,
  `Papers.arxiv_2609_39246.refR₀`: reference parameters $(k_0, \widetilde{\delta}, r_0)$ for
  $C_0$.
- `Papers.arxiv_2609_39246.exists_locallyClosed_coreSet_orderIso_levelOpenUnionP1`: Subclaim 4.4.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Proof of Theorem 4.9, Claim 4, Subclaim 4.4, Facts 1–5 (compiled lines
  742–977).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-- Reference level index $k_0 = 0$ for the core tree subdcpo $C_0$. -/
@[expose] def refK₀ : ℕ := 0

/-- Reference pair $\widetilde{\delta} = (0, 1) \in \Delta$ for the core tree subdcpo $C_0$. -/
@[expose] def refDelta₀ : Delta := ⟨0, 1, by decide⟩

/-- Reference root index $r_0 = 0$ for the core tree subdcpo $C_0$. -/
@[expose] def refR₀ : ℕ := 0

private abbrev RefCore : Type := coreSet refK₀ refDelta₀ refR₀

private lemma isClosed_withScott_image_of_orderIso' {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {s : Set P} (hs : IsClosed (WithScott.ofScott ⁻¹' s)) :
    IsClosed (WithScott.ofScott ⁻¹' (e '' s)) := by
  rw [isClosed_withScott_iff] at hs ⊢
  refine ⟨?_, ?_⟩
  · rintro _ y hyx ⟨x, hxs, rfl⟩
    refine ⟨e.symm y, hs.1 (e.symm_apply_le.mpr hyx) hxs, e.apply_symm_apply y⟩
  · intro D hDne hDdir u hu hDsub
    have himg : IsLUB (e.symm '' D) (e.symm u) :=
      ⟨by rintro _ ⟨d, hd, rfl⟩; exact e.symm.monotone (hu.1 hd),
       fun b hb ↦ e.symm_apply_le.mpr (hu.2 fun d hd ↦ e.symm_apply_le.mp (hb ⟨d, hd, rfl⟩))⟩
    have himg_dir : DirectedOn (· ≤ ·) (e.symm '' D) := by
      rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d, hd, h₁, h₂⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨e.symm d, ⟨d, hd, rfl⟩, e.symm.monotone h₁, e.symm.monotone h₂⟩
    refine ⟨e.symm u, hs.2 (hDne.image e.symm) himg_dir himg ?_, e.apply_symm_apply u⟩
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x, hxs, hxd⟩ := hDsub hd
    have hxd' : e x = d := hxd
    rw [← hxd', e.symm_apply_apply]
    exact hxs

private lemma isOpen_scott_image_of_orderIso' {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {s : Set P} (hs : IsOpen[scott P univ] s) :
    IsOpen[scott Q univ] (e '' s) := by
  let _ : TopologicalSpace P := scott P univ
  let _ : TopologicalSpace Q := scott Q univ
  have hcompl : (e '' s)ᶜ = e '' sᶜ := (Equiv.image_compl e.toEquiv s).symm
  rw [← compl_compl (e '' s), hcompl]
  exact isOpen_compl_iff.mpr (isClosed_withScott_image_of_orderIso' e (isClosed_compl_iff.mpr hs))

private lemma isDirectedComplete_levelSetB (k : ℕ) : Order.IsDirectedComplete (levelSetB k) where
  exists_isLUB D hDne hDdir := by
    obtain ⟨u, hu⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have huk : u ∈ levelSetB k :=
      directedSupClosed_levelSetB k (hDne.image Subtype.val)
        (directedOn_image.mpr hDdir) hu (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    refine ⟨⟨u, huk⟩, ⟨fun d hd ↦ hu.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu.2 ?_⟩⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

private lemma levelSetB_isLUB_iff {k : ℕ} {D : Set (levelSetB k)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : levelSetB k} :
    IsLUB D u ↔ IsLUB ((Subtype.val : levelSetB k → BaseB) '' D) u.1 := by
  constructor
  · intro hu
    have := isDirectedComplete_levelSetB k
    obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have hvk : v ∈ levelSetB k :=
      directedSupClosed_levelSetB k (hDne.image Subtype.val)
        (directedOn_image.mpr hDdir) hv (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    have huv : u = ⟨v, hvk⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
      fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    simpa [huv] using hv
  · intro hu'
    refine ⟨fun d hd ↦ hu'.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

private def levelOpenBase (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) : Set (levelSetB k) :=
  (Subtype.val : levelSetB k → BaseB) ⁻¹' (DcpoP1.base ⁻¹' levelOpenPieceP1 n₀ S k)

private lemma directedSupClosed_baseLeLevelP1' (n₀ : ℕ) {D : Set DcpoP1} (hDne : D.Nonempty)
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
  have hu_base : IsLUB D (DcpoP1.base u_B) := hD_eq ▸ (base_isLUB_iff hDBne).mpr hu_B
  have hu_B_mem : u_B ∈ leLevelSetB n₀ := by
    refine (isClosed_withScott_iff.mp (isClosed_withScott_leLevelSetB n₀)).2
      hDBne hDBdir hu_B fun b hb ↦ ?_
    obtain ⟨b', hb', hbeq⟩ := mem_baseLeLevelP1_iff.mp (hDsub hb)
    exact DcpoP1.base.inj hbeq ▸ hb'
  exact (hu.unique hu_base) ▸ ⟨u_B, hu_B_mem, rfl⟩

private lemma directedSupClosed_S_of_baseLe {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {D : Set DcpoP1} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {u : DcpoP1} (hu : IsLUB D u) (hDsub : D ⊆ S) : u ∈ S := by
  have hu_mem : u ∈ baseLeLevelP1 n₀ :=
    directedSupClosed_baseLeLevelP1' n₀ hDne hDdir hu (hDsub.trans hSsub)
  let D' : Set (baseLeLevelP1 n₀) := {d : baseLeLevelP1 n₀ | d.1 ∈ D}
  have hD'ne : D'.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨⟨d₀, hSsub (hDsub hd₀)⟩, hd₀⟩
  have hD'dir : DirectedOn (· ≤ ·) D' := fun d₁ hd₁ d₂ hd₂ ↦ by
    obtain ⟨c, hcD, h₁, h₂⟩ := hDdir d₁.1 hd₁ d₂.1 hd₂
    exact ⟨⟨c, hSsub (hDsub hcD)⟩, hcD, h₁, h₂⟩
  have hD'lub : IsLUB D' ⟨u, hu_mem⟩ :=
    ⟨fun d hd ↦ hu.1 hd, fun b hb ↦ hu.2 fun x hx ↦ hb (a := ⟨x, hSsub (hDsub hx)⟩) hx⟩
  exact (isClosed_withScott_iff.mp hScl).2 hD'ne hD'dir hD'lub fun _ hd ↦ hDsub hd

/-- **Fact 1** (`arxiv:2609.39246`, line 746): for each `k ≤ n₀`, the preimage of `O_k` in
`levelSetB k` is the intersection of a Scott-closed subset and a Scott-open subset of
`levelSetB k`. -/
private lemma exists_isClosed_isOpen_levelOpenBase {n₀ : ℕ} {S : Set DcpoP1}
    (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {k : ℕ} (hk : k ≤ n₀) :
    ∃ (F_k G_k : Set (levelSetB k)),
      IsClosed (WithScott.ofScott ⁻¹' F_k) ∧
      IsOpen[scott (levelSetB k) univ] G_k ∧
      levelOpenBase n₀ S k = F_k ∩ G_k := by
  let F_k : Set (levelSetB k) := (Subtype.val : levelSetB k → BaseB) ⁻¹' (DcpoP1.base ⁻¹' S)
  let K_k : Set DcpoP1 :=
    WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)
  let G_k : Set (levelSetB k) := (Subtype.val : levelSetB k → BaseB) ⁻¹' (DcpoP1.base ⁻¹' K_kᶜ)
  refine ⟨F_k, G_k, ?_, ?_, ?_⟩
  · rw [isClosed_withScott_iff]
    refine ⟨?_, ?_⟩
    · rintro b₂ b₁ h₁₂ (hb₂ : DcpoP1.base b₂.1 ∈ S)
      have hb₁_mem : DcpoP1.base b₁.1 ∈ baseLeLevelP1 n₀ :=
        mem_baseLeLevelP1_iff.mpr ⟨b₁.1, b₁.2.symm ▸ hk, rfl⟩
      have hlow := (isClosed_withScott_iff.mp hScl).1
      exact @hlow ⟨DcpoP1.base b₂.1, hSsub hb₂⟩ ⟨DcpoP1.base b₁.1, hb₁_mem⟩
        ((DcpoP1.base_le_base_iff b₁.1 b₂.1).mpr h₁₂) hb₂
    · intro D hDne hDdir u hu hDsub
      have hu_lub_B : IsLUB ((Subtype.val : levelSetB k → BaseB) '' D) u.1 :=
        (levelSetB_isLUB_iff hDne hDdir).mp hu
      have hu_lub_P1 : IsLUB (DcpoP1.base '' ((Subtype.val : levelSetB k → BaseB) '' D))
          (DcpoP1.base u.1) :=
        (base_isLUB_iff (hDne.image Subtype.val)).mpr hu_lub_B
      refine directedSupClosed_S_of_baseLe hSsub hScl
        ((hDne.image Subtype.val).image DcpoP1.base)
        (directedOn_image.mpr (directedOn_image.mpr hDdir)) hu_lub_P1 ?_
      rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
      exact hDsub hd
  · have hKcl : IsClosed (WithScott.ofScott ⁻¹' K_k) := isClosed_closure
    have hGcompl : G_kᶜ = (Subtype.val : levelSetB k → BaseB) ⁻¹' (DcpoP1.base ⁻¹' K_k) := by
      ext b; simp [G_k]
    have hGcompl_cl : IsClosed (WithScott.ofScott ⁻¹' G_kᶜ) := by
      rw [hGcompl, isClosed_withScott_iff]
      refine ⟨?_, ?_⟩
      · rintro b₂ b₁ h₁₂ (hb₂ : DcpoP1.base b₂.1 ∈ K_k)
        exact (isClosed_withScott_iff.mp hKcl).1
          ((DcpoP1.base_le_base_iff b₁.1 b₂.1).mpr h₁₂) hb₂
      · intro D hDne hDdir u hu hDsub
        have hu_lub_B : IsLUB ((Subtype.val : levelSetB k → BaseB) '' D) u.1 :=
          (levelSetB_isLUB_iff hDne hDdir).mp hu
        have hu_lub_P1 : IsLUB (DcpoP1.base '' ((Subtype.val : levelSetB k → BaseB) '' D))
            (DcpoP1.base u.1) :=
          (base_isLUB_iff (hDne.image Subtype.val)).mpr hu_lub_B
        refine (isClosed_withScott_iff.mp hKcl).2
          ((hDne.image Subtype.val).image DcpoP1.base)
          (directedOn_image.mpr (directedOn_image.mpr hDdir)) hu_lub_P1 ?_
        rintro _ ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact hDsub hd
    let _ : TopologicalSpace (levelSetB k) := scott (levelSetB k) univ
    rw [← compl_compl G_k]
    exact isOpen_compl_iff.mpr hGcompl_cl
  · ext b
    simp only [levelOpenBase, mem_preimage, mem_levelOpenPieceP1_iff, mem_regOpenLevelP1_iff,
      mem_inter_iff, mem_compl_iff, F_k, G_k, K_k]
    exact ⟨fun ⟨h1, _⟩ ↦ h1, fun h1 ↦ ⟨h1, ⟨b.1, b.2, rfl⟩⟩⟩

private def IsolatedNat : Set ℕ :=
  {m : ℕ | ∀ (δ : Delta) (r : ℕ) (t : TreeWord), m ≠ f δ (Word.ofCons r t)}

private def treeCompB (k : ℕ) (δ : Delta) (r : ℕ) : Set (levelSetB k) :=
  {b : levelSetB k | ∃ t : TreeWord, b.1.fst = f δ (Word.ofCons r t)}

private def isoCompB (k : ℕ) (m : ℕ) : Set (levelSetB k) :=
  {b : levelSetB k | b.1.fst = m}

private abbrev CompIdx : Type := (Delta × ℕ) ⊕ ℕ

private def compSet (k : ℕ) : CompIdx → Set (levelSetB k)
  | .inl p => treeCompB k p.1 p.2
  | .inr m => {b : levelSetB k | m ∈ IsolatedNat ∧ b.1.fst = m}

private lemma iUnion_compSet (k : ℕ) : (⋃ c : CompIdx, compSet k c) = univ := by
  ext b
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases h : ∃ (δ : Delta) (r : ℕ) (t : TreeWord), b.1.fst = f δ (Word.ofCons r t)
  · obtain ⟨δ, r, t, ht⟩ := h
    exact ⟨Sum.inl (δ, r), ⟨t, ht⟩⟩
  · push Not at h
    exact ⟨Sum.inr b.1.fst, ⟨h, rfl⟩⟩

private lemma compIdx_eq_of_le {k : ℕ} {c₁ c₂ : CompIdx} {b₁ b₂ : levelSetB k}
    (hb₁ : b₁ ∈ compSet k c₁) (hb₂ : b₂ ∈ compSet k c₂) (hle : b₁ ≤ b₂) : c₁ = c₂ := by
  have hfst_same : ∀ {m : ℕ} {c : CompIdx} {x y : levelSetB k},
      x ∈ compSet k c → x.1.fst = m → y.1.fst = m → y ∈ compSet k c := by
    intro m c x y hx hxm hym
    cases c with
    | inl p => obtain ⟨t, ht⟩ := hx; exact ⟨t, hym.trans (hxm.symm.trans ht)⟩
    | inr m' => exact ⟨hx.1, hym.trans (hxm.symm.trans hx.2)⟩
  have huniq : ∀ {c a : CompIdx} {x : levelSetB k},
      x ∈ compSet k c → x ∈ compSet k a → c = a := by
    intro c a x hxc hxa
    cases c with
    | inl p₁ =>
      obtain ⟨t₁, ht₁⟩ := hxc
      cases a with
      | inl p₂ =>
        obtain ⟨t₂, ht₂⟩ := hxa
        obtain ⟨hδ, hw⟩ := f_eq_f_iff.mp (ht₁.symm.trans ht₂)
        obtain ⟨hr, _⟩ := Word.ofCons_inj.mp hw
        exact congrArg Sum.inl (Prod.ext hδ hr)
      | inr m₂ => exact absurd (hxa.2.symm.trans ht₁) (hxa.1 p₁.1 p₁.2 t₁)
    | inr m₁ =>
      cases a with
      | inl p₂ =>
        obtain ⟨t₂, ht₂⟩ := hxa
        exact absurd (hxc.2.symm.trans ht₂) (hxc.1 p₂.1 p₂.2 t₂)
      | inr m₂ => exact congrArg Sum.inr (hxc.2.symm.trans hxa.2)
  rcases BaseB.le_iff_cases.mp hle with ⟨hfst, _⟩ |
    ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨δ, s, _, l, _, hb₁_eq, hb₂_eq, _⟩⟩
  · exact huniq hb₁ (hfst_same hb₂ hfst.symm rfl)
  · exfalso
    have h1 : b₁.1.snd = k := b₁.2
    have h2 : b₂.1.snd = k := b₂.2
    rw [hv, BaseB.snd_topAt, h1] at h2
    omega
  · exfalso
    have h1 : b₁.1.snd = k := b₁.2
    have h2 : b₂.1.snd = k := b₂.2
    rw [hv, BaseB.snd_topAt, h1] at h2
    omega
  · let r := s.val.head s.ne_nil
    let t := s.val.tail
    have hs_eq : Word.ofCons r t = s := Word.ext (List.cons_head_tail s.ne_nil)
    have hb₁_mem : b₁ ∈ compSet k (Sum.inl (δ, r)) := ⟨t, by rw [hb₁_eq, hs_eq]⟩
    have hb₂_mem : b₂ ∈ compSet k (Sum.inl (δ, r)) :=
      ⟨t ++ [l], by rw [hb₂_eq, BaseB.fst_topAt, ← Word.snoc_ofCons, hs_eq]⟩
    exact (huniq hb₁ hb₁_mem).trans (huniq hb₂ hb₂_mem).symm

private lemma isClosed_withScott_compSet (k : ℕ) (c : CompIdx) :
    IsClosed (WithScott.ofScott ⁻¹' compSet k c) := by
  rw [isClosed_withScott_iff]
  refine ⟨?_, ?_⟩
  · intro b₂ b₁ h₁₂ hb₂
    obtain ⟨c', hc'⟩ := mem_iUnion.mp ((iUnion_compSet k).symm ▸ mem_univ b₁)
    exact (compIdx_eq_of_le hc' hb₂ h₁₂) ▸ hc'
  · intro D hDne _ u hu hDsub
    obtain ⟨d₀, hd₀⟩ := hDne
    obtain ⟨c', hc'⟩ := mem_iUnion.mp ((iUnion_compSet k).symm ▸ mem_univ u)
    exact (compIdx_eq_of_le (hDsub hd₀) hc' (hu.1 hd₀)).symm ▸ hc'

private def swapDelta (δ₁ δ₂ γ : Delta) : Delta :=
  if γ = δ₁ then δ₂ else if γ = δ₂ then δ₁ else γ

private lemma swapDelta_self (δ₁ δ₂ γ : Delta) :
    swapDelta δ₁ δ₂ (swapDelta δ₁ δ₂ γ) = γ := by
  by_cases h1 : γ = δ₁ <;> by_cases h2 : γ = δ₂ <;> simp [swapDelta, h1, h2]

private lemma swapDelta_eq_iff (δ₁ δ₂ γ₁ γ₂ : Delta) :
    swapDelta δ₁ δ₂ γ₁ = γ₂ ↔ γ₁ = swapDelta δ₁ δ₂ γ₂ :=
  ⟨fun h ↦ by rw [← h, swapDelta_self], fun h ↦ by rw [h, swapDelta_self]⟩

private def swapBaseL (δ₁ δ₂ : Delta) : BaseL → BaseL
  | .top => .top
  | .elem γ x => .elem (swapDelta δ₁ δ₂ γ) x

private lemma swapBaseL_self (δ₁ δ₂ : Delta) (z : BaseL) :
    swapBaseL δ₁ δ₂ (swapBaseL δ₁ δ₂ z) = z := by
  cases z with | top => rfl | elem γ x => simp [swapBaseL, swapDelta_self]

private lemma swapBaseL_le_iff (δ₁ δ₂ : Delta) (z₁ z₂ : BaseL) :
    swapBaseL δ₁ δ₂ z₁ ≤ swapBaseL δ₁ δ₂ z₂ ↔ z₁ ≤ z₂ := by
  cases z₁ with
  | top => cases z₂ <;> simp [swapBaseL]
  | elem γ₁ x₁ =>
    cases z₂ with
    | top => simp [swapBaseL, ← BaseL.top_eq]
    | elem γ₂ x₂ => simp [swapBaseL, swapDelta_eq_iff, swapDelta_self]

private noncomputable def treeCompOrderIso (k : ℕ) (δ : Delta) (r : ℕ) :
    treeCompB k δ r ≃o RefCore where
  toFun b :=
    let t := Classical.choose b.2
    ⟨coreNode refK₀ refDelta₀ refR₀ t (swapBaseL δ refDelta₀ b.1.1.val),
      coreNode_mem_coreSet _ _ _ t _⟩
  invFun x :=
    let t := Classical.choose x.2
    let z := Classical.choose (Classical.choose_spec x.2)
    ⟨⟨⟨f δ (Word.ofCons r t), k, swapBaseL δ refDelta₀ z⟩, rfl⟩, ⟨t, rfl⟩⟩
  left_inv b := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    set y : RefCore := ⟨coreNode refK₀ refDelta₀ refR₀ (Classical.choose b.2)
      (swapBaseL δ refDelta₀ b.1.1.val), coreNode_mem_coreSet _ _ _ _ _⟩
    have hy : y.1 = coreNode refK₀ refDelta₀ refR₀ (Classical.choose b.2)
        (swapBaseL δ refDelta₀ b.1.1.val) := rfl
    have hspec := Classical.choose_spec (Classical.choose_spec y.2)
    obtain ⟨ht', hz'⟩ := coreNode_inj.mp (hspec.symm.trans hy)
    have ht : b.1.1.fst = f δ (Word.ofCons r (Classical.choose b.2)) := Classical.choose_spec b.2
    ext
    · change f δ (Word.ofCons r (Classical.choose y.2)) = b.1.1.fst
      rw [ht', ← ht]
    · exact b.1.2.symm
    · change swapBaseL δ refDelta₀ (Classical.choose (Classical.choose_spec y.2)) = b.1.1.val
      rw [hz', swapBaseL_self]
  right_inv x := by
    apply Subtype.ext; dsimp only
    set t := Classical.choose x.2
    set z := Classical.choose (Classical.choose_spec x.2)
    have hx : x.1 = coreNode refK₀ refDelta₀ refR₀ t z :=
      Classical.choose_spec (Classical.choose_spec x.2)
    set b : treeCompB k δ r :=
      ⟨⟨⟨f δ (Word.ofCons r t), k, swapBaseL δ refDelta₀ z⟩, rfl⟩, ⟨t, rfl⟩⟩
    have ht' : b.1.1.fst = f δ (Word.ofCons r (Classical.choose b.2)) := Classical.choose_spec b.2
    change coreNode refK₀ refDelta₀ refR₀ (Classical.choose b.2)
      (swapBaseL δ refDelta₀ (swapBaseL δ refDelta₀ z)) = x.1
    obtain ⟨_, hw⟩ := f_eq_f_iff.mp ht'
    obtain ⟨_, hteq⟩ := Word.ofCons_inj.mp hw
    rw [← hteq, swapBaseL_self, ← hx]
  map_rel_iff' {b₁ b₂} := by
    set t₁ := Classical.choose b₁.2
    set t₂ := Classical.choose b₂.2
    have ht₁ : b₁.1.1.fst = f δ (Word.ofCons r t₁) := Classical.choose_spec b₁.2
    have ht₂ : b₂.1.1.fst = f δ (Word.ofCons r t₂) := Classical.choose_spec b₂.2
    have hk₁ : b₁.1.1.snd = k := b₁.1.2
    have hk₂ : b₂.1.1.snd = k := b₂.1.2
    change (⟨f refDelta₀ (Word.ofCons refR₀ t₁), refK₀, swapBaseL δ refDelta₀ b₁.1.1.val⟩ : BaseB) ≤
      ⟨f refDelta₀ (Word.ofCons refR₀ t₂), refK₀, swapBaseL δ refDelta₀ b₂.1.1.val⟩ ↔
      b₁.1.1 ≤ b₂.1.1
    rw [BaseB.le_iff_cases, BaseB.le_iff_cases]
    simp only [ht₁, ht₂, hk₁, hk₂, f_eq_f_iff, Word.ofCons_inj, true_and, swapBaseL_le_iff]
    constructor
    · rintro (⟨ht_eq, hval⟩ | ⟨htop, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨δ', s, j, l, hjl, hu, hv, _⟩⟩)
      · exact Or.inl ⟨ht_eq, hval⟩
      · simp [BaseB.topAt_def] at hv
      · simp [BaseB.topAt_def] at hv
      · have hufst := congrArg BaseB.fst hu
        have huval := congrArg BaseB.val hu
        have hvfst := congrArg BaseB.fst hv
        simp only [BaseB.topAt_def] at hufst huval hvfst
        obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hufst; subst hδ'
        obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hvfst
        have hval1 : b₁.1.1.val = .elem δ (.nat j) := by
          rw [← swapBaseL_self δ refDelta₀ b₁.1.1.val, huval]; simp [swapBaseL, swapDelta]
        have hval2 : b₂.1.1.val = .top := by
          rw [← swapBaseL_self δ refDelta₀ b₂.1.1.val, htop]; rfl
        refine Or.inr ⟨hval2, Or.inr (Or.inr ⟨δ, Word.ofCons r t₁, j, l, hjl,
          BaseB.ext ht₁ hk₁ hval1, ?_, trivial⟩)⟩
        rw [← hw1, Word.snoc_ofCons] at hw2
        have hw2' : Word.ofCons r t₂ = (Word.ofCons r t₁).snoc l := by
          rw [Word.snoc_ofCons, (Word.ofCons_inj.mp hw2).2]
        exact BaseB.ext (ht₂.trans (congrArg (f δ) hw2')) hk₂ hval2
    · rintro (⟨ht_eq, hval⟩ | ⟨htop, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨δ', s, j, l, hjl, hu, hv, _⟩⟩)
      · exact Or.inl ⟨ht_eq, hval⟩
      · have h2 := congrArg BaseB.snd hv; simp [BaseB.snd_topAt, hk₂] at h2
      · have h2 := congrArg BaseB.snd hv; simp [BaseB.snd_topAt, hk₂] at h2
      · have hufst := congrArg BaseB.fst hu
        have huval := congrArg BaseB.val hu
        have hvfst := congrArg BaseB.fst hv
        rw [ht₁] at hufst
        rw [ht₂] at hvfst
        simp only [BaseB.topAt_def] at hufst huval hvfst
        obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hufst; subst hδ'
        obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hvfst
        have hval1 : swapBaseL δ refDelta₀ b₁.1.1.val = .elem refDelta₀ (.nat j) := by
          rw [huval]; simp [swapBaseL, swapDelta]
        have hval2 : swapBaseL δ refDelta₀ b₂.1.1.val = .top := by rw [htop]; rfl
        refine Or.inr ⟨hval2, Or.inr (Or.inr ⟨refDelta₀, Word.ofCons refR₀ t₁, j, l, hjl,
          BaseB.ext rfl rfl hval1, ?_, trivial⟩)⟩
        rw [← hw1, Word.snoc_ofCons] at hw2
        have hw2' : Word.ofCons refR₀ t₂ = (Word.ofCons refR₀ t₁).snoc l := by
          rw [Word.snoc_ofCons, (Word.ofCons_inj.mp hw2).2]
        exact BaseB.ext (congrArg (f refDelta₀) hw2') rfl hval2

private def refLeafSet : Set RefCore :=
  {x : RefCore | ∃ z : BaseL, x.1 = coreNode refK₀ refDelta₀ refR₀ [] z}

private lemma isClosed_withScott_refLeafSet : IsClosed (WithScott.ofScott ⁻¹' refLeafSet) := by
  rw [isClosed_withScott_iff]
  refine ⟨?_, ?_⟩
  · rintro x y hyx ⟨zx, hxeq⟩
    obtain ⟨sy, zy, hyeq⟩ := y.2
    have hle : (⟨f refDelta₀ (Word.ofCons refR₀ sy), refK₀, zy⟩ : BaseB) ≤
        ⟨f refDelta₀ (Word.ofCons refR₀ []), refK₀, zx⟩ := by
      rw [← DcpoP1.base_le_base_iff, ← coreNode_def, ← coreNode_def, ← hyeq, ← hxeq]
      exact hyx
    rcases BaseB.le_iff_cases.mp hle with ⟨hfst, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨_, s, _, l, _, _, hv, _⟩⟩
    · simp only at hfst
      obtain ⟨_, hw⟩ := f_eq_f_iff.mp hfst
      obtain ⟨_, rfl⟩ := Word.ofCons_inj.mp hw
      exact ⟨zy, hyeq⟩
    · simp [BaseB.topAt_def] at hv
    · simp [BaseB.topAt_def] at hv
    · exfalso
      simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv
      obtain ⟨_, hw⟩ := f_eq_f_iff.mp hv.1
      have hlen : (Word.ofCons refR₀ []).val.length = (s.snoc l).val.length :=
        congrArg (fun w : Word ↦ w.val.length) hw
      rw [Word.val_ofCons, Word.val_snoc, List.length_cons, List.length_nil, List.length_append,
        List.length_cons, List.length_nil] at hlen
      have := List.length_pos_iff.mpr s.ne_nil
      omega
  · intro D hDne hDdir u hu hDsub
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      exact hu.unique hgt.isLUB ▸ hDsub hgt.1
    · let D' : Set DcpoP1 := (Subtype.val : RefCore → DcpoP1) '' D
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, ⟨d, hdD, rfl⟩, hgmax⟩
        exact hg ⟨d, hdD, fun x hx ↦ hgmax ⟨x, hx, rfl⟩⟩
      obtain ⟨s, ⟨hlub, hcases⟩, _⟩ :=
        directedOn_no_greatest_coreSet (by rintro _ ⟨d, _, rfl⟩; exact d.2)
          (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hD'nog
      have hueq : u.1 = coreTop refK₀ refDelta₀ refR₀ s :=
        ((coreSet_isLUB_iff hDne hDdir).mp hu).unique hlub
      obtain ⟨d₀, hd₀⟩ := hDne
      obtain ⟨z₀, hd₀eq⟩ := hDsub hd₀
      have hs_nil : s = [] := by
        rcases hcases with hsub | ⟨hsub, _⟩
        · rcases hsub ⟨d₀, hd₀, rfl⟩ with ⟨k₀, γ, _, h⟩ | ⟨w, γ, h⟩
          · exact (coreNode_inj.mp (hd₀eq.symm.trans h)).1.symm
          · exact (coreNode_inj.mp (hd₀eq.symm.trans h)).1.symm
        · obtain ⟨k₀, h⟩ := hsub ⟨d₀, hd₀, rfl⟩
          exact (coreNode_inj.mp (hd₀eq.symm.trans h)).1.symm
      subst hs_nil
      exact ⟨.top, hueq⟩

private noncomputable def isoCompOrderIso (k : ℕ) (m : ℕ) (hm : m ∈ IsolatedNat) :
    isoCompB k m ≃o refLeafSet where
  toFun b :=
    ⟨⟨coreNode refK₀ refDelta₀ refR₀ [] b.1.1.val, coreNode_mem_coreSet _ _ _ [] _⟩,
      ⟨b.1.1.val, rfl⟩⟩
  invFun x :=
    let z := Classical.choose x.2
    ⟨⟨⟨m, k, z⟩, rfl⟩, rfl⟩
  left_inv b := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    have hspec := Classical.choose_spec
      (⟨b.1.1.val, rfl⟩ : ∃ z, coreNode refK₀ refDelta₀ refR₀ [] b.1.1.val =
        coreNode refK₀ refDelta₀ refR₀ [] z)
    obtain ⟨_, hz⟩ := coreNode_inj.mp hspec.symm
    ext
    · exact b.2.symm
    · exact b.1.2.symm
    · exact hz
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    exact (Classical.choose_spec x.2).symm
  map_rel_iff' {b₁ b₂} := by
    have hm₁ : b₁.1.1.fst = m := b₁.2
    have hm₂ : b₂.1.1.fst = m := b₂.2
    have hk₁ : b₁.1.1.snd = k := b₁.1.2
    have hk₂ : b₂.1.1.snd = k := b₂.1.2
    change (⟨f refDelta₀ (Word.ofCons refR₀ []), refK₀, b₁.1.1.val⟩ : BaseB) ≤
      ⟨f refDelta₀ (Word.ofCons refR₀ []), refK₀, b₂.1.1.val⟩ ↔ b₁.1.1 ≤ b₂.1.1
    rw [BaseB.le_iff_cases, BaseB.le_iff_cases]
    constructor
    · rintro (⟨_, _, hval⟩ | ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨_, s, _, l, _, _, hv, _⟩⟩)
      · exact Or.inl ⟨hm₁.trans hm₂.symm, hk₁.trans hk₂.symm, hval⟩
      · simp [BaseB.topAt_def] at hv
      · simp [BaseB.topAt_def] at hv
      · exfalso
        simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv
        obtain ⟨_, hw⟩ := f_eq_f_iff.mp hv.1
        have hlen : (Word.ofCons refR₀ []).val.length = (s.snoc l).val.length :=
          congrArg (fun w : Word ↦ w.val.length) hw
        rw [Word.val_ofCons, Word.val_snoc, List.length_cons, List.length_nil, List.length_append,
          List.length_cons, List.length_nil] at hlen
        have := List.length_pos_iff.mpr s.ne_nil
        omega
    · rintro (⟨_, _, hval⟩ | ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨δ', s, _, _, _, hu, _, _⟩⟩)
      · exact Or.inl ⟨rfl, rfl, hval⟩
      · have h2 := congrArg BaseB.snd hv; simp [BaseB.snd_topAt, hk₁, hk₂] at h2
      · have h2 := congrArg BaseB.snd hv; simp [BaseB.snd_topAt, hk₁, hk₂] at h2
      · exfalso
        have hfst : m = f δ' s := hm₁.symm.trans (congrArg BaseB.fst hu)
        let r := s.val.head s.ne_nil
        let t := s.val.tail
        have hs_eq : Word.ofCons r t = s := Word.ext (List.cons_head_tail s.ne_nil)
        exact hm δ' r t (hfst.trans (congrArg (f δ') hs_eq.symm))

private def compTarget : CompIdx → Set RefCore
  | .inl _ => univ
  | .inr _ => refLeafSet

private lemma isClosed_withScott_compTarget (c : CompIdx) :
    IsClosed (WithScott.ofScott ⁻¹' compTarget c) := by
  cases c with
  | inl _ => simp [compTarget]
  | inr _ => exact isClosed_withScott_refLeafSet

/-- **Fact 2** (`arxiv:2609.39246`, line 758): each component `compSet k c` is order-isomorphic to
`compTarget c` (`C₀` or `H₀`). -/
private noncomputable def compOrderIso (k : ℕ) (c : CompIdx) (hne : (compSet k c).Nonempty) :
    compSet k c ≃o compTarget c :=
  match c with
  | .inl (δ, r) =>
    (treeCompOrderIso k δ r).trans
      { toEquiv := (Equiv.Set.univ RefCore).symm, map_rel_iff' := Iff.rfl }
  | .inr m =>
    have hm : m ∈ IsolatedNat := by
      obtain ⟨_, hb⟩ := hne
      exact hb.1
    let e : compSet k (.inr m) ≃o isoCompB k m :=
      { toEquiv :=
          { toFun := fun x ↦ ⟨x.1, x.2.2⟩
            invFun := fun x ↦ ⟨x.1, hm, x.2⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        map_rel_iff' := Iff.rfl }
    e.trans (isoCompOrderIso k m hm)

private def coreChild (j : ℕ) : Set RefCore :=
  {x : RefCore | ∃ (s : TreeWord) (z : BaseL), x.1 = coreNode refK₀ refDelta₀ refR₀ (j :: s) z}

private noncomputable def coreChildOrderIso (j : ℕ) : RefCore ≃o coreChild j where
  toFun x :=
    let s := Classical.choose x.2
    let z := Classical.choose (Classical.choose_spec x.2)
    ⟨⟨coreNode refK₀ refDelta₀ refR₀ (j :: s) z, coreNode_mem_coreSet _ _ _ _ _⟩, ⟨s, z, rfl⟩⟩
  invFun y :=
    let s := Classical.choose y.2
    let z := Classical.choose (Classical.choose_spec y.2)
    ⟨coreNode refK₀ refDelta₀ refR₀ s z, coreNode_mem_coreSet _ _ _ _ _⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    set s := Classical.choose x.2
    set z := Classical.choose (Classical.choose_spec x.2)
    have hspec := Classical.choose_spec (Classical.choose_spec
      (⟨s, z, rfl⟩ : ∃ s' z', coreNode refK₀ refDelta₀ refR₀ (j :: s) z =
        coreNode refK₀ refDelta₀ refR₀ (j :: s') z'))
    obtain ⟨hs, hz⟩ := coreNode_inj.mp hspec.symm
    obtain ⟨_, hs_eq⟩ := List.cons.inj hs
    exact (congrArg₂ (coreNode refK₀ refDelta₀ refR₀) hs_eq hz).trans
      (Classical.choose_spec (Classical.choose_spec x.2)).symm
  right_inv y := by
    apply Subtype.ext; apply Subtype.ext; dsimp only
    set s := Classical.choose y.2
    set z := Classical.choose (Classical.choose_spec y.2)
    have hspec := Classical.choose_spec (Classical.choose_spec
      (coreNode_mem_coreSet refK₀ refDelta₀ refR₀ s z))
    obtain ⟨hs_eq, hz_eq⟩ := coreNode_inj.mp hspec.symm
    exact (congrArg₂ (coreNode refK₀ refDelta₀ refR₀) (congrArg (j :: ·) hs_eq) hz_eq).trans
      (Classical.choose_spec (Classical.choose_spec y.2)).symm
  map_rel_iff' {x y} := by
    set sx := Classical.choose x.2
    set zx := Classical.choose (Classical.choose_spec x.2)
    set sy := Classical.choose y.2
    set zy := Classical.choose (Classical.choose_spec y.2)
    have hx : x.1 = coreNode refK₀ refDelta₀ refR₀ sx zx :=
      Classical.choose_spec (Classical.choose_spec x.2)
    have hy : y.1 = coreNode refK₀ refDelta₀ refR₀ sy zy :=
      Classical.choose_spec (Classical.choose_spec y.2)
    change (⟨f refDelta₀ (Word.ofCons refR₀ (j :: sx)), refK₀, zx⟩ : BaseB) ≤
      ⟨f refDelta₀ (Word.ofCons refR₀ (j :: sy)), refK₀, zy⟩ ↔ x.1 ≤ y.1
    have hxy : (x.1 ≤ y.1) ↔ (⟨f refDelta₀ (Word.ofCons refR₀ sx), refK₀, zx⟩ : BaseB) ≤
        ⟨f refDelta₀ (Word.ofCons refR₀ sy), refK₀, zy⟩ := by
      rw [hx, hy, coreNode_def, coreNode_def, DcpoP1.base_le_base_iff]
    rw [hxy, BaseB.le_iff_cases, BaseB.le_iff_cases]
    simp only [f_eq_f_iff, Word.ofCons_inj, List.cons.injEq, true_and]
    constructor
    · rintro (⟨hs_eq, hval⟩ | ⟨htop, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨δ', s, p, l, hpl, hu, hv, _⟩⟩)
      · exact Or.inl ⟨hs_eq, hval⟩
      · simp [BaseB.topAt_def] at hv
      · simp [BaseB.topAt_def] at hv
      · have hufst := congrArg BaseB.fst hu
        have huval := congrArg BaseB.val hu
        have hvfst := congrArg BaseB.fst hv
        simp only [BaseB.topAt_def] at hufst huval hvfst
        obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hufst; subst hδ'
        obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hvfst
        have hsy : j :: sy = (j :: sx) ++ [l] := by
          rw [← hw1, Word.snoc_ofCons] at hw2
          exact (Word.ofCons_inj.mp hw2).2
        simp only [List.cons_append, List.cons.injEq, true_and] at hsy
        refine Or.inr ⟨htop, Or.inr (Or.inr ⟨refDelta₀, Word.ofCons refR₀ sx, p, l, hpl,
          BaseB.ext rfl rfl huval, ?_, trivial⟩)⟩
        rw [hsy, ← Word.snoc_ofCons, htop]; rfl
    · rintro (⟨hs_eq, hval⟩ | ⟨htop, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ |
        ⟨δ', s, p, l, hpl, hu, hv, _⟩⟩)
      · exact Or.inl ⟨hs_eq, hval⟩
      · simp [BaseB.topAt_def] at hv
      · simp [BaseB.topAt_def] at hv
      · have hufst := congrArg BaseB.fst hu
        have huval := congrArg BaseB.val hu
        have hvfst := congrArg BaseB.fst hv
        simp only [BaseB.topAt_def] at hufst huval hvfst
        obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hufst; subst hδ'
        obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hvfst
        have hsy : sy = sx ++ [l] := by
          rw [← hw1, Word.snoc_ofCons] at hw2
          exact (Word.ofCons_inj.mp hw2).2
        refine Or.inr ⟨htop, Or.inr (Or.inr ⟨refDelta₀, Word.ofCons refR₀ (j :: sx), p, l, hpl,
          BaseB.ext rfl rfl huval, ?_, trivial⟩)⟩
        rw [hsy, ← List.cons_append, ← Word.snoc_ofCons, htop]; rfl

private lemma coreChild_idx_eq_of_le {j₁ j₂ : ℕ} {x y : RefCore} (hx : x ∈ coreChild j₁)
    (hy : y ∈ coreChild j₂) (hle : x ≤ y) : j₁ = j₂ := by
  obtain ⟨s₁, z₁, hxeq⟩ := hx
  obtain ⟨s₂, z₂, hyeq⟩ := hy
  have hle' : (⟨f refDelta₀ (Word.ofCons refR₀ (j₁ :: s₁)), refK₀, z₁⟩ : BaseB) ≤
      ⟨f refDelta₀ (Word.ofCons refR₀ (j₂ :: s₂)), refK₀, z₂⟩ := by
    rw [← DcpoP1.base_le_base_iff, ← coreNode_def, ← coreNode_def, ← hxeq, ← hyeq]
    exact hle
  rcases BaseB.le_iff_cases.mp hle' with ⟨hfst, _⟩ |
    ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨δ', s, _, l, _, hu, hv, _⟩⟩
  · simp only at hfst
    obtain ⟨_, hw⟩ := f_eq_f_iff.mp hfst
    obtain ⟨_, hs⟩ := Word.ofCons_inj.mp hw
    exact (List.cons.inj hs).1
  · exfalso; simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv; omega
  · exfalso; simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv; omega
  · simp only [BaseB.topAt_def, BaseB.mk.injEq] at hu hv
    obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hu.1; subst hδ'
    obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hv.1
    rw [← hw1, Word.snoc_ofCons] at hw2
    obtain ⟨_, hs⟩ := Word.ofCons_inj.mp hw2
    exact (List.cons.inj hs).1.symm

/-- **Fact 3** (`arxiv:2609.39246`, line 839): each child subtree `Q_j` is Scott-open in `C₀`. -/
private lemma isOpen_scott_coreChild (j : ℕ) : IsOpen[scott RefCore univ] (coreChild j) := by
  rw [isOpen_scott_iff]
  refine ⟨?_, ?_⟩
  · rintro x y hxy ⟨s₁, z₁, hxeq⟩
    obtain ⟨s₂, z₂, hyeq⟩ := y.2
    have hle' : (⟨f refDelta₀ (Word.ofCons refR₀ (j :: s₁)), refK₀, z₁⟩ : BaseB) ≤
        ⟨f refDelta₀ (Word.ofCons refR₀ s₂), refK₀, z₂⟩ := by
      rw [← DcpoP1.base_le_base_iff, ← coreNode_def, ← coreNode_def, ← hxeq, ← hyeq]
      exact hxy
    rcases BaseB.le_iff_cases.mp hle' with ⟨hfst, _⟩ |
      ⟨_, ⟨_, _, _, _, _, hv⟩ | ⟨_, _, _, _, _, hv⟩ | ⟨δ', s, _, l, _, hu, hv, _⟩⟩
    · simp only at hfst
      obtain ⟨_, hw⟩ := f_eq_f_iff.mp hfst
      obtain ⟨_, hs⟩ := Word.ofCons_inj.mp hw
      exact ⟨s₁, z₂, by rw [hyeq, hs]⟩
    · exfalso; simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv; omega
    · exfalso; simp only [BaseB.topAt_def, BaseB.mk.injEq] at hv; omega
    · simp only [BaseB.topAt_def, BaseB.mk.injEq] at hu hv
      obtain ⟨hδ', hw1⟩ := f_eq_f_iff.mp hu.1; subst hδ'
      obtain ⟨_, hw2⟩ := f_eq_f_iff.mp hv.1
      rw [← hw1, Word.snoc_ofCons] at hw2
      obtain ⟨_, hs⟩ := Word.ofCons_inj.mp hw2
      exact ⟨s₁ ++ [l], z₂, by rw [hyeq, ← List.cons_append, hs]⟩
  · intro D hDne hDdir u hu ⟨su, zu, hueq⟩
    by_cases huD : u ∈ D
    · exact ⟨u, huD, ⟨su, zu, hueq⟩⟩
    · have hDnog : ¬ ∃ g, IsGreatest D g := by
        rintro ⟨g, hgD, hgmax⟩
        exact huD ((hu.unique ⟨hgmax, fun _ hb ↦ hb hgD⟩) ▸ hgD)
      let D' : Set DcpoP1 := (Subtype.val : RefCore → DcpoP1) '' D
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, ⟨d, hdD, rfl⟩, hgmax⟩
        exact hDnog ⟨d, hdD, fun x hx ↦ hgmax ⟨x, hx, rfl⟩⟩
      obtain ⟨s, ⟨hlub, hcases⟩, _⟩ :=
        directedOn_no_greatest_coreSet (by rintro _ ⟨d, _, rfl⟩; exact d.2)
          (hDne.image Subtype.val) (directedOn_image.mpr hDdir) hD'nog
      have hutop : u.1 = coreTop refK₀ refDelta₀ refR₀ s :=
        ((coreSet_isLUB_iff hDne hDdir).mp hu).unique hlub
      obtain ⟨d₀, hd₀⟩ := hDne
      have hs_eq : s = j :: su := (coreNode_inj.mp (hueq.symm.trans hutop)).1.symm
      subst hs_eq
      refine ⟨d₀, hd₀, ?_⟩
      rcases hcases with hsub | ⟨hsub, _⟩
      · rcases hsub ⟨d₀, hd₀, rfl⟩ with ⟨k₀, γ, _, hd₀eq⟩ | ⟨w, γ, hd₀eq⟩
        · exact ⟨su, .elem γ (.nat k₀), hd₀eq⟩
        · exact ⟨su, .elem γ (.word w), hd₀eq⟩
      · obtain ⟨k₀, hd₀eq⟩ := hsub ⟨d₀, hd₀, rfl⟩
        exact ⟨su, .elem refDelta₀ (.nat k₀), hd₀eq⟩

@[ext]
private structure ActiveIdx (n₀ : ℕ) (S : Set DcpoP1) where
  k : ℕ
  c : CompIdx
  hk : k ≤ n₀
  hne : (levelOpenBase n₀ S k ∩ compSet k c).Nonempty

private lemma ActiveIdx.compNonempty {n₀ : ℕ} {S : Set DcpoP1} (i : ActiveIdx n₀ S) :
    (compSet i.k i.c).Nonempty :=
  i.hne.mono inter_subset_right

private instance instCountableActiveIdx (n₀ : ℕ) (S : Set DcpoP1) :
    Countable (ActiveIdx n₀ S) := by
  have _ : Countable Delta :=
    Function.Injective.countable (f := fun d : Delta ↦ (d.fst, d.snd)) fun _ _ h ↦
      Delta.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2
  exact Function.Injective.countable (f := fun i : ActiveIdx n₀ S ↦ (i.k, i.c)) fun _ _ h ↦
    ActiveIdx.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

private noncomputable def coreChildEmb (j : ℕ) (x : RefCore) : RefCore :=
  (coreChildOrderIso j x).1

private lemma coreChildEmb_mem (j : ℕ) (x : RefCore) :
    coreChildEmb j x ∈ coreChild j :=
  (coreChildOrderIso j x).2

private lemma coreChildEmb_injective (j : ℕ) :
    Function.Injective (coreChildEmb j) :=
  fun _ _ hxy ↦ (coreChildOrderIso j).injective (Subtype.ext hxy)

private lemma coreChildEmb_le_iff (j : ℕ) {x y : RefCore} :
    coreChildEmb j x ≤ coreChildEmb j y ↔ x ≤ y :=
  (coreChildOrderIso j).map_rel_iff

private lemma exists_closed_open_activePiece {n₀ : ℕ} {S : Set DcpoP1} {k : ℕ} {c : CompIdx}
    (hne : (compSet k c).Nonempty)
    {F_k G_k : Set (levelSetB k)} (hFk : IsClosed (WithScott.ofScott ⁻¹' F_k))
    (hGk : IsOpen[scott (levelSetB k) univ] G_k) (hOk : levelOpenBase n₀ S k = F_k ∩ G_k) :
    ∃ (B_i U_i : Set RefCore),
      IsClosed (WithScott.ofScott ⁻¹' B_i) ∧
      IsOpen[scott RefCore univ] U_i ∧
      B_i ∩ U_i =
        (Subtype.val : compTarget c → RefCore) ''
          ((compOrderIso k c hne) '' ((Subtype.val : compSet k c → levelSetB k) ⁻¹'
            levelOpenBase n₀ S k)) := by
  let θ := compOrderIso k c hne
  let B₀ : Set (compTarget c) := θ '' ((Subtype.val : compSet k c → levelSetB k) ⁻¹' F_k)
  let W₀ : Set (compTarget c) := θ '' ((Subtype.val : compSet k c → levelSetB k) ⁻¹' G_k)
  let B_i : Set RefCore := (Subtype.val : compTarget c → RefCore) '' B₀
  let W_i : Set RefCore := (Subtype.val : compTarget c → RefCore) '' W₀
  let U_i : Set RefCore := (compTarget c \ W_i)ᶜ
  have hcomp_cl := isClosed_withScott_compSet k c
  have hB_cl : IsClosed (WithScott.ofScott ⁻¹' B_i) := by
    have hpre_cl : IsClosed (WithScott.ofScott ⁻¹'
        ((Subtype.val : compSet k c → levelSetB k) ⁻¹' F_k)) := by
      have := isDirectedComplete_levelSetB k
      rw [isClosed_scott_subtype_iff_of_isClosed hcomp_cl, Subtype.image_preimage_val,
        preimage_inter]
      exact hcomp_cl.inter hFk
    have hB₀_cl : IsClosed (WithScott.ofScott ⁻¹' B₀) :=
      isClosed_withScott_image_of_orderIso' θ hpre_cl
    rw [isClosed_scott_subtype_iff_of_isClosed (isClosed_withScott_compTarget c)] at hB₀_cl
    exact hB₀_cl
  have hU_open : IsOpen[scott RefCore univ] U_i := by
    have hpre_cl : IsClosed (WithScott.ofScott ⁻¹'
        ((Subtype.val : compSet k c → levelSetB k) ⁻¹' G_kᶜ)) := by
      have := isDirectedComplete_levelSetB k
      rw [isClosed_scott_subtype_iff_of_isClosed hcomp_cl, Subtype.image_preimage_val,
        preimage_inter]
      let _ : TopologicalSpace (levelSetB k) := scott (levelSetB k) univ
      exact hcomp_cl.inter (isClosed_compl_iff.mpr hGk)
    have hpre_open : IsOpen[scott (compSet k c) univ]
        ((Subtype.val : compSet k c → levelSetB k) ⁻¹' G_k) := by
      let _ : TopologicalSpace (compSet k c) := scott (compSet k c) univ
      rw [← compl_compl ((Subtype.val : compSet k c → levelSetB k) ⁻¹' G_k)]
      exact isOpen_compl_iff.mpr hpre_cl
    have hW₀_open : IsOpen[scott (compTarget c) univ] W₀ :=
      isOpen_scott_image_of_orderIso' θ hpre_open
    have hW₀c_cl : IsClosed (WithScott.ofScott ⁻¹' W₀ᶜ) := by
      let _ : TopologicalSpace (compTarget c) := scott (compTarget c) univ
      exact isClosed_compl_iff.mpr hW₀_open
    rw [isClosed_scott_subtype_iff_of_isClosed (isClosed_withScott_compTarget c)] at hW₀c_cl
    have hdiff_eq : compTarget c \ W_i = (Subtype.val : compTarget c → RefCore) '' W₀ᶜ := by
      ext x
      simp only [mem_sdiff, mem_image, mem_compl_iff]
      refine ⟨fun ⟨hxT, hnotW⟩ ↦ ⟨⟨x, hxT⟩, fun hxW₀ ↦ hnotW ⟨⟨x, hxT⟩, hxW₀, rfl⟩, rfl⟩,
        fun ⟨y, hyW₀, hyx⟩ ↦ ⟨hyx ▸ y.2, fun ⟨y', hy'W₀, hy'x⟩ ↦ ?_⟩⟩
      exact hyW₀ (Subtype.ext (hyx.trans hy'x.symm) ▸ hy'W₀)
    let _ : TopologicalSpace RefCore := scott RefCore univ
    rw [← hdiff_eq] at hW₀c_cl
    exact isOpen_compl_iff.mpr hW₀c_cl
  refine ⟨B_i, U_i, hB_cl, hU_open, ?_⟩
  ext x
  simp only [B_i, U_i, W_i, B₀, W₀, mem_inter_iff, mem_compl_iff, mem_sdiff, mem_image,
    mem_preimage, hOk]
  constructor
  · rintro ⟨⟨y, ⟨b, hbF, hby⟩, hyx⟩, hnot⟩
    refine ⟨y, ⟨b, ⟨hbF, ?_⟩, hby⟩, hyx⟩
    by_contra hbG
    refine hnot ⟨hyx ▸ y.2, ?_⟩
    rintro ⟨y', ⟨b', hb'G, hby'⟩, hy'x⟩
    have hbb' : b = b' := θ.injective (hby.trans ((Subtype.ext (hyx.trans hy'x.symm)) ▸ hby'.symm))
    exact hbG (hbb' ▸ hb'G)
  · rintro ⟨y, ⟨b, ⟨hbF, hbG⟩, hby⟩, hyx⟩
    exact ⟨⟨y, ⟨b, hbF, hby⟩, hyx⟩, fun h ↦ h.2 ⟨y, ⟨b, hbG, hby⟩, hyx⟩⟩

private lemma assemble_coreChild_locallyClosed {ι : Type*} (ν : ι → ℕ) (hν : Function.Injective ν)
    (B U : ι → Set RefCore)
    (hB : ∀ i, IsClosed (WithScott.ofScott ⁻¹' B i))
    (hU : ∀ i, IsOpen[scott RefCore univ] (U i)) :
    ∃ (F_sharp U_sharp : Set RefCore),
      IsClosed (WithScott.ofScott ⁻¹' F_sharp) ∧
      IsOpen[scott RefCore univ] U_sharp ∧
      F_sharp ∩ U_sharp = ⋃ i : ι, coreChildEmb (ν i) '' (B i ∩ U i) := by
  let _ : TopologicalSpace RefCore := scott RefCore univ
  let Q : Set RefCore := ⋃ i : ι, coreChild (ν i)
  let F : Set RefCore := ⋃ i : ι, coreChildEmb (ν i) '' B i
  let U_sharp : Set RefCore := ⋃ i : ι, coreChildEmb (ν i) '' U i
  let F_sharp : Set RefCore := WithScott.toScott ⁻¹' closure (WithScott.toScott '' F)
  have hUsharp_open : IsOpen[scott RefCore univ] U_sharp := by
    refine isOpen_iUnion fun i ↦ ?_
    have himg : coreChildEmb (ν i) '' U i =
        (Subtype.val : coreChild (ν i) → RefCore) '' ((coreChildOrderIso (ν i)) '' U i) := by
      ext x
      simp only [coreChildEmb, mem_image]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ ⟨coreChildOrderIso (ν i) u, ⟨u, hu, rfl⟩, hux⟩,
        fun ⟨y, ⟨u, hu, huy⟩, hyx⟩ ↦ ⟨u, hu, by rw [← hyx, ← huy]⟩⟩
    rw [himg, ← isOpen_scott_subtype_iff_of_isOpen (isOpen_scott_coreChild (ν i))]
    exact isOpen_scott_image_of_orderIso' (coreChildOrderIso (ν i)) (hU i)
  have hQdiffF_open : IsOpen[scott RefCore univ] (Q \ F) := by
    have hdiff_eq : Q \ F = ⋃ i : ι, (coreChild (ν i) \ coreChildEmb (ν i) '' B i) := by
      ext x
      simp only [Q, F, mem_sdiff, mem_iUnion, not_exists]
      refine ⟨fun ⟨⟨i, hxi⟩, hnotF⟩ ↦ ⟨i, hxi, hnotF i⟩,
        fun ⟨i, hxi, hnotFi⟩ ↦ ⟨⟨i, hxi⟩, fun i' ⟨y, hyB, hyx⟩ ↦ ?_⟩⟩
      have hx' : x ∈ coreChild (ν i') := by rw [← hyx]; exact coreChildEmb_mem (ν i') y
      have hii' : i = i' := hν (coreChild_idx_eq_of_le hxi hx' le_rfl)
      subst hii'
      exact hnotFi ⟨y, hyB, hyx⟩
    rw [hdiff_eq]
    refine isOpen_iUnion fun i ↦ ?_
    have himg : coreChild (ν i) \ coreChildEmb (ν i) '' B i =
        (Subtype.val : coreChild (ν i) → RefCore) '' ((coreChildOrderIso (ν i)) '' (B i)ᶜ) := by
      ext x
      simp only [coreChildEmb, mem_sdiff, mem_image, mem_compl_iff]
      refine ⟨fun ⟨hxC, hnotF⟩ ↦ ⟨⟨x, hxC⟩,
          ⟨(coreChildOrderIso (ν i)).symm ⟨x, hxC⟩,
            fun hB' ↦ hnotF ⟨(coreChildOrderIso (ν i)).symm ⟨x, hxC⟩, hB', by simp⟩,
            by simp⟩, rfl⟩,
        fun ⟨y, ⟨z, hzB, hzy⟩, hyx⟩ ↦ ⟨hyx ▸ y.2, fun ⟨z', hz'B, hz'x⟩ ↦ ?_⟩⟩
      have hzz' : z = z' :=
        coreChildEmb_injective (ν i) ((congrArg Subtype.val hzy).trans (hyx.trans hz'x.symm))
      exact hzB (hzz' ▸ hz'B)
    rw [himg, ← isOpen_scott_subtype_iff_of_isOpen (isOpen_scott_coreChild (ν i))]
    exact isOpen_scott_image_of_orderIso' (coreChildOrderIso (ν i))
      (isOpen_compl_iff.mpr (hB i))
  have hFsharpQ : F_sharp ∩ Q = F := by
    refine Subset.antisymm (fun x ⟨hxFs, hxQ⟩ ↦ ?_) (fun x hxF ↦ ⟨subset_closure ⟨x, hxF, rfl⟩, ?_⟩)
    · have hsub : WithScott.toScott '' F ⊆ WithScott.ofScott ⁻¹' (Q \ F)ᶜ := by
        rintro _ ⟨y, hyF, rfl⟩ ⟨_, hnotF⟩
        exact hnotF hyF
      have hmin := closure_minimal hsub (isClosed_compl_iff.mpr hQdiffF_open)
      by_contra hnotF
      exact hmin hxFs ⟨hxQ, hnotF⟩
    · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxF
      obtain ⟨y, _, rfl⟩ := hxi
      exact mem_iUnion.mpr ⟨i, coreChildEmb_mem (ν i) y⟩
  refine ⟨F_sharp, U_sharp, isClosed_closure, hUsharp_open, ?_⟩
  have hUQ : U_sharp ⊆ Q := by
    intro x hx
    simp only [U_sharp, Q, mem_iUnion, mem_image] at hx ⊢
    rcases hx with ⟨i, y, _, rfl⟩
    exact ⟨i, coreChildEmb_mem (ν i) y⟩
  have h1 : F_sharp ∩ U_sharp = F ∩ U_sharp := by
    rw [← hFsharpQ, inter_assoc, inter_eq_self_of_subset_right hUQ]
  rw [h1]
  ext x
  simp only [F, U_sharp, mem_inter_iff, mem_iUnion, mem_image]
  constructor
  · rintro ⟨⟨i, y, hyB, hyx⟩, ⟨i', y', hy'U, hy'x⟩⟩
    have hxC : x ∈ coreChild (ν i) := by rw [← hyx]; exact coreChildEmb_mem (ν i) y
    have hxC' : x ∈ coreChild (ν i') := by rw [← hy'x]; exact coreChildEmb_mem (ν i') y'
    have hii' : i = i' := hν (coreChild_idx_eq_of_le hxC hxC' le_rfl)
    subst hii'
    have hyy' : y = y' := coreChildEmb_injective (ν i) (hyx.trans hy'x.symm)
    exact ⟨i, y, ⟨hyB, hyy' ▸ hy'U⟩, hyx⟩
  · rintro ⟨i, y, ⟨hyB, hyU⟩, hyx⟩
    exact ⟨⟨i, y, hyB, hyx⟩, ⟨i, y, hyU, hyx⟩⟩

private structure PieceCoverData (n₀ : ℕ) (S : Set DcpoP1) where
  B : ActiveIdx n₀ S → Set RefCore
  U : ActiveIdx n₀ S → Set RefCore
  hB : ∀ i, IsClosed (WithScott.ofScott ⁻¹' B i)
  hU : ∀ i, IsOpen[scott RefCore univ] (U i)
  hBU : ∀ i, B i ∩ U i =
    (Subtype.val : compTarget i.c → RefCore) ''
      ((compOrderIso i.k i.c i.compNonempty) ''
        ((Subtype.val : compSet i.k i.c → levelSetB i.k) ⁻¹' levelOpenBase n₀ S i.k))

private noncomputable def mkPieceCoverData {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S))) :
    PieceCoverData n₀ S :=
  let hfact1 : ∀ k : ℕ, ∃ (F_k G_k : Set (levelSetB k)),
      k ≤ n₀ → IsClosed (WithScott.ofScott ⁻¹' F_k) ∧
        IsOpen[scott (levelSetB k) univ] G_k ∧ levelOpenBase n₀ S k = F_k ∩ G_k := fun k ↦ by
    by_cases hk : k ≤ n₀
    · obtain ⟨F_k, G_k, hFk, hGk, hOk⟩ := exists_isClosed_isOpen_levelOpenBase hSsub hScl hk
      exact ⟨F_k, G_k, fun _ ↦ ⟨hFk, hGk, hOk⟩⟩
    · exact ⟨∅, ∅, fun h ↦ absurd h hk⟩
  let hpiece : ∀ i : ActiveIdx n₀ S, ∃ (B_i U_i : Set RefCore),
      IsClosed (WithScott.ofScott ⁻¹' B_i) ∧
      IsOpen[scott RefCore univ] U_i ∧
      B_i ∩ U_i = (Subtype.val : compTarget i.c → RefCore) ''
        ((compOrderIso i.k i.c i.compNonempty) ''
          ((Subtype.val : compSet i.k i.c → levelSetB i.k) ⁻¹'
            levelOpenBase n₀ S i.k)) := fun i ↦
    have h1 := Classical.choose_spec (Classical.choose_spec (hfact1 i.k)) i.hk
    exists_closed_open_activePiece i.compNonempty h1.1 h1.2.1 h1.2.2
  { B := fun i ↦ Classical.choose (hpiece i)
    U := fun i ↦ Classical.choose (Classical.choose_spec (hpiece i))
    hB := fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpiece i))).1
    hU := fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpiece i))).2.1
    hBU := fun i ↦ (Classical.choose_spec (Classical.choose_spec (hpiece i))).2.2 }

private lemma exists_activeIdx_of_mem_levelOpenUnionP1 {n₀ : ℕ} {S : Set DcpoP1}
    (x : levelOpenUnionP1 n₀ S) :
    ∃ (i : ActiveIdx n₀ S) (b : compSet i.k i.c),
      b.1 ∈ levelOpenBase n₀ S i.k ∧ x.1 = DcpoP1.base b.1.1 := by
  obtain ⟨k, hk, hxk⟩ := mem_levelOpenUnionP1_iff.mp x.2
  obtain ⟨_, b₀, hb₀k, hxeq⟩ := mem_levelOpenPieceP1_iff.mp hxk
  let bL : levelSetB k := ⟨b₀, hb₀k⟩
  have hbL_open : bL ∈ levelOpenBase n₀ S k := by
    change DcpoP1.base b₀ ∈ levelOpenPieceP1 n₀ S k
    exact hxeq ▸ hxk
  obtain ⟨c, hc⟩ := mem_iUnion.mp ((iUnion_compSet k).symm ▸ mem_univ bL)
  exact ⟨⟨k, c, hk, ⟨bL, hbL_open, hc⟩⟩, ⟨bL, hc⟩, hbL_open, hxeq⟩

private noncomputable def activeYMap {n₀ : ℕ} {S : Set DcpoP1} (ν : ActiveIdx n₀ S → ℕ)
    (x : levelOpenUnionP1 n₀ S) : RefCore :=
  let h := exists_activeIdx_of_mem_levelOpenUnionP1 x
  let i := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  coreChildEmb (ν i) (compOrderIso i.k i.c i.compNonempty b).1

private lemma activeYMap_spec {n₀ : ℕ} {S : Set DcpoP1} (ν : ActiveIdx n₀ S → ℕ)
    (x : levelOpenUnionP1 n₀ S) :
    ∃ (i : ActiveIdx n₀ S) (b : compSet i.k i.c),
      b.1 ∈ levelOpenBase n₀ S i.k ∧
      x.1 = DcpoP1.base b.1.1 ∧
      activeYMap ν x = coreChildEmb (ν i) (compOrderIso i.k i.c i.compNonempty b).1 := by
  let h := exists_activeIdx_of_mem_levelOpenUnionP1 x
  let i := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hb := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨i, b, hb.1, hb.2, rfl⟩

private lemma exists_activeIdx_of_mem_cover {n₀ : ℕ} {S : Set DcpoP1}
    (ν : ActiveIdx n₀ S → ℕ) (cov : PieceCoverData n₀ S)
    {z : RefCore} (hz : z ∈ ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i)) :
    ∃ (i : ActiveIdx n₀ S) (b : compSet i.k i.c),
      b.1 ∈ levelOpenBase n₀ S i.k ∧
      z = coreChildEmb (ν i) (compOrderIso i.k i.c i.compNonempty b).1 := by
  obtain ⟨i, y, hyBU, hyz⟩ := mem_iUnion.mp hz
  rw [cov.hBU i] at hyBU
  obtain ⟨y', ⟨b, hb_open, hby'⟩, hy'y⟩ := hyBU
  refine ⟨i, b, hb_open, hyz.symm.trans ?_⟩
  rw [← hy'y, ← hby']

private noncomputable def activeZMap {n₀ : ℕ} {S : Set DcpoP1}
    (ν : ActiveIdx n₀ S → ℕ) (cov : PieceCoverData n₀ S)
    {z : RefCore} (hz : z ∈ ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i)) :
    DcpoP1 :=
  let h := exists_activeIdx_of_mem_cover ν cov hz
  let b := Classical.choose (Classical.choose_spec h)
  DcpoP1.base b.1.1

private lemma activeZMap_spec {n₀ : ℕ} {S : Set DcpoP1}
    (ν : ActiveIdx n₀ S → ℕ) (cov : PieceCoverData n₀ S)
    {z : RefCore} (hz : z ∈ ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i)) :
    ∃ (i : ActiveIdx n₀ S) (b : compSet i.k i.c),
      b.1 ∈ levelOpenBase n₀ S i.k ∧
      z = coreChildEmb (ν i) (compOrderIso i.k i.c i.compNonempty b).1 ∧
      activeZMap ν cov hz = DcpoP1.base b.1.1 := by
  let h := exists_activeIdx_of_mem_cover ν cov hz
  let i := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  have hb := Classical.choose_spec (Classical.choose_spec h)
  exact ⟨i, b, hb.1, hb.2, rfl⟩

private noncomputable def buildOrderIsoFromCover {n₀ : ℕ} {S : Set DcpoP1}
    (hSsub : S ⊆ baseLeLevelP1 n₀)
    (ν : ActiveIdx n₀ S → ℕ) (hν : Function.Injective ν)
    (cov : PieceCoverData n₀ S) (F_sharp U_sharp : Set RefCore)
    (hZ_eq : F_sharp ∩ U_sharp =
      ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i)) :
    levelOpenUnionP1 n₀ S ≃o (F_sharp ∩ U_sharp : Set RefCore) where
  toFun x := ⟨activeYMap ν x, by
    obtain ⟨i, b, hb, _, hy⟩ := activeYMap_spec ν x
    rw [hZ_eq, hy]
    refine mem_iUnion.mpr ⟨i, ⟨(compOrderIso i.k i.c i.compNonempty b).1, ?_, rfl⟩⟩
    rw [cov.hBU i]
    exact ⟨compOrderIso i.k i.c i.compNonempty b, ⟨b, hb, rfl⟩, rfl⟩⟩
  invFun z :=
    have hz_in : z.1 ∈ ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i) := by
      rw [← hZ_eq]; exact z.2
    ⟨activeZMap ν cov hz_in, by
      obtain ⟨i, b, hb, _, hz⟩ := activeZMap_spec ν cov hz_in
      rw [hz]
      exact mem_levelOpenUnionP1_iff.mpr ⟨i.k, i.hk, hb⟩⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    obtain ⟨i, b, hb, hxeq, hy⟩ := activeYMap_spec ν x
    have hz_mem : activeYMap ν x ∈
        ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i) := by
      rw [hy]
      refine mem_iUnion.mpr ⟨i, ⟨(compOrderIso i.k i.c i.compNonempty b).1, ?_, rfl⟩⟩
      rw [cov.hBU i]
      exact ⟨compOrderIso i.k i.c i.compNonempty b, ⟨b, hb, rfl⟩, rfl⟩
    obtain ⟨i', b', _, hy', hz⟩ := activeZMap_spec ν cov hz_mem
    have hν_eq : ν i = ν i' :=
      coreChild_idx_eq_of_le (hy ▸ coreChildEmb_mem (ν i) _)
        (hy' ▸ coreChildEmb_mem (ν i') _) le_rfl
    have hii' : i = i' := hν hν_eq
    subst hii'
    have hbb' : b = b' :=
      (compOrderIso i.k i.c i.compNonempty).injective
        (Subtype.ext (coreChildEmb_injective (ν i) (hy.symm.trans hy')))
    change activeZMap ν cov hz_mem = x.1
    rw [hz, ← hbb', ← hxeq]
  right_inv z := by
    apply Subtype.ext; dsimp only
    have hz_in : z.1 ∈ ⋃ i : ActiveIdx n₀ S, coreChildEmb (ν i) '' (cov.B i ∩ cov.U i) := by
      rw [← hZ_eq]; exact z.2
    obtain ⟨i, b, hb, hz, hx⟩ := activeZMap_spec ν cov hz_in
    have hx_mem : activeZMap ν cov hz_in ∈ levelOpenUnionP1 n₀ S := by
      rw [hx]
      exact mem_levelOpenUnionP1_iff.mpr ⟨i.k, i.hk, hb⟩
    obtain ⟨i', b', hb', hx', hy⟩ := activeYMap_spec ν ⟨_, hx_mem⟩
    have hbase_eq : b.1.1 = b'.1.1 := DcpoP1.base.inj (hx.symm.trans hx')
    have hk_eq : i.k = i'.k := by
      by_contra hne
      have hb1 : DcpoP1.base b'.1.1 ∈ levelOpenPieceP1 n₀ S i.k := by
        rw [← hbase_eq]; exact hb
      exact not_le_of_mem_levelOpenPieceP1_ne hSsub hb1 hb' hne le_rfl
    have hc_eq : i.c = i'.c := by
      rcases i with ⟨k₁, c₁, hk₁, hne₁⟩
      rcases i' with ⟨k₂, c₂, hk₂, hne₂⟩
      dsimp only at hk_eq
      subst hk_eq
      exact compIdx_eq_of_le b.2 b'.2 (by change b.1.1 ≤ b'.1.1; rw [hbase_eq])
    have hii' : i = i' := ActiveIdx.ext hk_eq hc_eq
    subst hii'
    have hbb' : b = b' := Subtype.ext (Subtype.ext hbase_eq)
    change activeYMap ν ⟨_, hx_mem⟩ = z.1
    rw [hy, ← hbb', ← hz]
  map_rel_iff' {x y} := by
    obtain ⟨ix, bx, hbx, hxeq, hyx⟩ := activeYMap_spec ν x
    obtain ⟨iy, by_, hby, hyeq, hyy⟩ := activeYMap_spec ν y
    change activeYMap ν x ≤ activeYMap ν y ↔ x.1 ≤ y.1
    rw [hyx, hyy]
    by_cases hixy : ix = iy
    · subst hixy
      rw [coreChildEmb_le_iff, Subtype.coe_le_coe,
        (compOrderIso ix.k ix.c ix.compNonempty).map_rel_iff]
      change bx.1.1 ≤ by_.1.1 ↔ x.1 ≤ y.1
      rw [hxeq, hyeq, DcpoP1.base_le_base_iff]
    · constructor
      · intro hle
        exfalso
        have hν_eq : ν ix = ν iy :=
          coreChild_idx_eq_of_le (coreChildEmb_mem (ν ix) _) (coreChildEmb_mem (ν iy) _) hle
        exact hixy (hν hν_eq)
      · intro hle
        exfalso
        have hle' : DcpoP1.base bx.1.1 ≤ DcpoP1.base by_.1.1 := by
          rw [← hxeq, ← hyeq]; exact hle
        by_cases hk : ix.k = iy.k
        · rcases ix with ⟨kx, cx, hkx, hnex⟩
          rcases iy with ⟨ky, cy, hky, hney⟩
          dsimp only at hk
          subst hk
          have hc_eq : cx = cy :=
            compIdx_eq_of_le bx.2 by_.2 ((DcpoP1.base_le_base_iff _ _).mp hle')
          exact hixy (ActiveIdx.ext rfl hc_eq)
        · exact not_le_of_mem_levelOpenPieceP1_ne hSsub hbx hby hk hle'

/-- **Subclaim 4.4** (`arxiv:2609.39246`, line 742): for any Scott-closed subset `S ⊆ B_{\le n₀}`,
the dense Scott-open union `Y = ⋃ k ≤ n₀, O_k` is order-isomorphic to `F♯ ∩ U♯` for some
Scott-closed `F♯ ∈ Γ C₀` and Scott-open `U♯ ∈ σ(C₀)` in `C₀ = coreSet 0 (0, 1) 0`. -/
theorem exists_locallyClosed_coreSet_orderIso_levelOpenUnionP1
    {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S))) :
    ∃ (F_sharp U_sharp : Set (coreSet refK₀ refDelta₀ refR₀)),
      IsClosed (WithScott.ofScott ⁻¹' F_sharp) ∧
      IsOpen[scott (coreSet refK₀ refDelta₀ refR₀) univ] U_sharp ∧
      Nonempty (levelOpenUnionP1 n₀ S ≃o
        (F_sharp ∩ U_sharp : Set (coreSet refK₀ refDelta₀ refR₀))) := by
  obtain ⟨ν, hν⟩ := Countable.exists_injective_nat (ActiveIdx n₀ S)
  let cov := mkPieceCoverData hSsub hScl
  obtain ⟨F_sharp, U_sharp, hFcl, hUopen, hZ_eq⟩ :=
    assemble_coreChild_locallyClosed ν hν cov.B cov.U cov.hB cov.hU
  exact ⟨F_sharp, U_sharp, hFcl, hUopen,
    ⟨buildOrderIsoFromCover hSsub ν hν cov F_sharp U_sharp hZ_eq⟩⟩

end Papers.arxiv_2609_39246
