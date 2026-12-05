module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.FactorP2Claims

import Mathlib.Data.Set.Finite.Lemmas

/-!
# Scott Sobriety of $\Sigma \Gamma P_2$ from Scott Sobriety of $\Sigma \Gamma P_1$

This module formalizes **Lemma 4.10** and **Theorem 4.11** of Zhengmao He, "The product of two
Scott sober complete lattices is not always Scott sober" (`arXiv:2609.39246`, compiled lines
996–1317):

- **Downward closure in $P_1$** (`downwardClosureP1`): $U_W = \mathord{\downarrow}_{P_1} W$ for
  $W \subseteq B$.
- **Lemma 4.10** (`isClosed_withScott_downwardClosureP1`,
  `isOpen_scott_baseImg_downwardClosureP1`, `quasiSober_gamma_subtype_leLevel_of_p1Sober`): for
  any $n \in \mathbb{N}$ and Scott-closed $W \subseteq B_{\le n}$, $U_W$ is Scott-closed in
  $P_1$, $W$ (identified with `DcpoP1.base '' W`) is Scott-open in $U_W$, and if
  $\Sigma \Gamma P_1$ is sober then $\Sigma \Gamma W$ is sober.
- **Theorem 4.11** (`quasiSober_gamma_dcpoP2_of_p1Sober`): if $\Sigma \Gamma P_1$ is sober, then
  $\Sigma \Gamma P_2$ is sober.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemma 4.10 and Theorem 4.11 (compiled lines 996–1317).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Downward Closure `downwardClosureP1` in `DcpoP1` -/

/-- Downward closure $U_W = \mathord{\downarrow}_{P_1} W$ of a subset $W \subseteq B$ in
`DcpoP1`. -/
@[expose] def downwardClosureP1 (W : Set BaseB) : Set DcpoP1 :=
  {x : DcpoP1 | ∃ w ∈ W, x ≤ DcpoP1.base w}

/-- Unfolding equation for `downwardClosureP1`. -/
theorem downwardClosureP1_def (W : Set BaseB) :
    downwardClosureP1 W = {x : DcpoP1 | ∃ w ∈ W, x ≤ DcpoP1.base w} := rfl

@[simp, grind =] theorem mem_downwardClosureP1_iff {W : Set BaseB} {x : DcpoP1} :
    x ∈ downwardClosureP1 W ↔ ∃ w ∈ W, x ≤ DcpoP1.base w := Iff.rfl

private lemma base_mem_downwardClosureP1_iff {W : Set BaseB}
    (hWcl : IsClosed (WithScott.ofScott ⁻¹' W)) (b : BaseB) :
    DcpoP1.base b ∈ downwardClosureP1 W ↔ b ∈ W := by
  refine ⟨fun ⟨w, hwW, hbw⟩ ↦ (IsScott.isLowerSet_of_isClosed hWcl) hbw hwW, ?_⟩
  exact fun hbW ↦ ⟨b, hbW, le_rfl⟩

private lemma top_notMem_downwardClosureP1 (W : Set BaseB) :
    DcpoP1.top ∉ downwardClosureP1 W := by
  rintro ⟨w, _, hle⟩
  exact DcpoP1.not_top_le_base w hle

private lemma chain_mem_downwardClosureP1_iff {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (h : ℕ → ℕ) (r : ℕ) :
    DcpoP1.chain h r ∈ downwardClosureP1 W ↔
      ∃ k : ℕ, r ≤ k ∧ k ≤ n ∧ BaseB.topAt (h k) k ∈ W := by
  constructor
  · rintro ⟨w, hwW, hle⟩
    obtain ⟨k, hrk, rfl⟩ := (DcpoP1.chain_le_base_iff h r w).mp hle
    exact ⟨k, hrk, hWsub hwW, hwW⟩
  · rintro ⟨k, hrk, _, htopW⟩
    exact ⟨BaseB.topAt (h k) k, htopW, (DcpoP1.chain_le_base_iff h r _).mpr ⟨k, hrk, rfl⟩⟩

private lemma finite_chain_index_downwardClosureP1 {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (h : ℕ → ℕ) :
    {r : ℕ | DcpoP1.chain h r ∈ downwardClosureP1 W}.Finite := by
  refine (finite_le_nat n).subset fun r hr ↦ ?_
  obtain ⟨k, hrk, hkn, _⟩ := (chain_mem_downwardClosureP1_iff hWsub h r).mp hr
  exact hrk.trans hkn

private lemma subset_base_image_of_directedOn_no_greatest {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (hWcl : IsClosed (WithScott.ofScott ⁻¹' W))
    {D : Set DcpoP1} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    (hnog : ¬ ∃ g, IsGreatest D g) (hDsub : D ⊆ downwardClosureP1 W) :
    D ⊆ DcpoP1.base '' W := by
  rcases directedOn_no_greatest_p1 hDne hDdir hnog with
    ⟨_, _, _, _, _, rfl, _, _⟩ | ⟨h, _, hSinf, _, _⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨b, (base_mem_downwardClosureP1_iff hWcl b).mp (hDsub ⟨b, hb, rfl⟩), rfl⟩
  · exfalso
    exact hSinf ((finite_chain_index_downwardClosureP1 hWsub h).subset fun _ hr ↦ hDsub hr)

/-! ### 2. Lemma 4.10 (`isClosed_withScott_downwardClosureP1`,
`isOpen_scott_baseImg_downwardClosureP1`, `quasiSober_gamma_subtype_leLevel_of_p1Sober`) -/

/-- **Lemma 4.10 (Part 1)** (`arxiv:2609.39246`, lines 996–1043): For any $n \in \mathbb{N}$ and
Scott-closed $W \subseteq B_{\le n}$, the downward closure $U_W = \mathord{\downarrow}_{P_1} W$ is
Scott-closed in $P_1$. -/
theorem isClosed_withScott_downwardClosureP1 {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (hWcl : IsClosed (WithScott.ofScott ⁻¹' W)) :
    IsClosed (WithScott.ofScott ⁻¹' downwardClosureP1 W) := by
  rw [isClosed_withScott_iff]
  refine ⟨fun x y hyx ⟨w, hwW, hxw⟩ ↦ ⟨w, hwW, hyx.trans hxw⟩, ?_⟩
  intro D hDne hDdir u hu hDsub
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgt⟩ := hg
    rw [hu.unique hgt.isLUB]
    exact hDsub hgt.1
  · rcases directedOn_no_greatest_p1 hDne hDdir hg with
      ⟨D_B, m, n₀, hDBne, hDBdir, hDeq, hBLUB, hPLUB⟩ | ⟨h, _, hSinf, _, _⟩
    · have hDBsub : D_B ⊆ W := by
        intro b hb
        have hbD : DcpoP1.base b ∈ D := hDeq ▸ mem_image_of_mem DcpoP1.base hb
        exact (base_mem_downwardClosureP1_iff hWcl b).mp (hDsub hbD)
      have htopW : BaseB.topAt m n₀ ∈ W :=
        (isClosed_withScott_iff.mp hWcl).2 hDBne hDBdir hBLUB hDBsub
      rw [hu.unique hPLUB]
      exact (base_mem_downwardClosureP1_iff hWcl _).mpr htopW
    · exfalso
      exact hSinf ((finite_chain_index_downwardClosureP1 hWsub h).subset fun _ hr ↦ hDsub hr)

/-- **Lemma 4.10 (Part 2)** (`arxiv:2609.39246`, lines 996–1050): For any $n \in \mathbb{N}$ and
Scott-closed $W \subseteq B_{\le n}$, the base copy of $W$ is Scott-open in
$U_W = \mathord{\downarrow}_{P_1} W$. -/
theorem isOpen_scott_baseImg_downwardClosureP1 {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (hWcl : IsClosed (WithScott.ofScott ⁻¹' W)) :
    IsOpen[scott (downwardClosureP1 W) univ]
      ((Subtype.val : downwardClosureP1 W → DcpoP1) ⁻¹' (DcpoP1.base '' W)) := by
  rw [isOpen_scott_iff]
  refine ⟨?_, ?_⟩
  · intro x y hxy ⟨b, hbW, hbx⟩
    have hx : x.1 = DcpoP1.base b := hbx.symm
    have hle : DcpoP1.base b ≤ y.1 := hx ▸ hxy
    cases hy : y.1 with
    | base b' =>
      have hyUW : DcpoP1.base b' ∈ downwardClosureP1 W := hy ▸ y.2
      exact ⟨b', (base_mem_downwardClosureP1_iff hWcl b').mp hyUW, hy.symm⟩
    | chain h r =>
      rw [hy] at hle
      exact absurd hle (DcpoP1.not_base_le_chain b h r)
    | top =>
      exact absurd (hy ▸ y.2) (top_notMem_downwardClosureP1 W)
  · intro D hDne hDdir u hu huV
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      have hug : u = g := hu.unique hgt.isLUB
      exact ⟨g, hgt.1, hug ▸ huV⟩
    · let D' : Set DcpoP1 := (Subtype.val : downwardClosureP1 W → DcpoP1) '' D
      have hD'ne : D'.Nonempty := hDne.image _
      have hD'dir : DirectedOn (· ≤ ·) D' := directedOn_image.mpr hDdir
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨_, ⟨d, hdD, rfl⟩, hgmax⟩
        exact hg ⟨d, hdD, fun x hxD ↦ hgmax ⟨x, hxD, rfl⟩⟩
      have hD'sub : D' ⊆ downwardClosureP1 W := by
        rintro _ ⟨d, _, rfl⟩
        exact d.2
      have hsub_img :=
        subset_base_image_of_directedOn_no_greatest hWsub hWcl hD'ne hD'dir hD'nog hD'sub
      obtain ⟨d₀, hd₀D⟩ := hDne
      exact ⟨d₀, hd₀D, hsub_img ⟨d₀, hd₀D, rfl⟩⟩

private def gammaOrderIsoOfOrderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) : Gamma P ≃o Gamma Q :=
  let hhomeo : WithScott P ≃ₜ WithScott Q := withScottHomeomorphOfOrderIso e
  { toFun := fun G ↦
      ⟨hhomeo '' (G : Set (WithScott P)),
        hhomeo.isClosedEmbedding.isClosed_iff_image_isClosed.mp G.isClosed⟩
    invFun := fun H ↦
      ⟨hhomeo.symm '' (H : Set (WithScott Q)),
        hhomeo.symm.isClosedEmbedding.isClosed_iff_image_isClosed.mp H.isClosed⟩
    left_inv := fun G ↦ by ext x; simp
    right_inv := fun H ↦ by ext x; simp
    map_rel_iff' := by
      intro G₁ G₂
      change (hhomeo '' (G₁ : Set (WithScott P))) ⊆ (hhomeo '' (G₂ : Set (WithScott P))) ↔
        (G₁ : Set (WithScott P)) ⊆ (G₂ : Set (WithScott P))
      exact Set.image_subset_image_iff hhomeo.injective }

private def ofBaseP1 : DcpoP1 → BaseB
  | .base b => b
  | .chain _ _ => BaseB.topAt 0 0
  | .top => BaseB.topAt 0 0

/-- **Lemma 4.10 (Part 3)** (`arxiv:2609.39246`, lines 996–1053): If $\Sigma \Gamma P_1$ is sober,
then for every $n \in \mathbb{N}$ and Scott-closed $W \subseteq B_{\le n}$, $\Sigma \Gamma W$ is
sober. -/
theorem quasiSober_gamma_subtype_leLevel_of_p1Sober
    (hP1 : QuasiSober (WithScott (Gamma DcpoP1)))
    {n : ℕ} {W : Set BaseB}
    (hWsub : W ⊆ leLevelSetB n) (hWcl : IsClosed (WithScott.ofScott ⁻¹' W)) :
    QuasiSober (WithScott (Gamma W)) := by
  let UW : Set DcpoP1 := downwardClosureP1 W
  have hUWcl : IsClosed (WithScott.ofScott ⁻¹' UW) :=
    isClosed_withScott_downwardClosureP1 hWsub hWcl
  have hInter₁ : QuasiSober (WithScott (Gamma (UW ∩ univ : Set DcpoP1))) :=
    quasiSober_gamma_inter hUWcl (@isOpen_univ DcpoP1 (scott DcpoP1 univ)) hP1
  let e₁ : (UW ∩ univ : Set DcpoP1) ≃o UW :=
    { toFun := fun x ↦ ⟨x.1, x.2.1⟩
      invFun := fun x ↦ ⟨x.1, x.2, trivial⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hUWsob : QuasiSober (WithScott (Gamma UW)) :=
    (quasiSober_withScott_iff_of_orderIso (gammaOrderIsoOfOrderIso e₁)).mp hInter₁
  have _ : Order.IsDirectedComplete UW := isDirectedComplete_subtype_of_isClosed_scott hUWcl
  let VW : Set UW := (Subtype.val : UW → DcpoP1) ⁻¹' (DcpoP1.base '' W)
  have hVWopen : IsOpen[scott UW univ] VW :=
    isOpen_scott_baseImg_downwardClosureP1 hWsub hWcl
  have hInter₂ : QuasiSober (WithScott (Gamma (univ ∩ VW : Set UW))) :=
    quasiSober_gamma_inter isClosed_univ hVWopen hUWsob
  have hbase_eq : ∀ x : (univ ∩ VW : Set UW), DcpoP1.base (ofBaseP1 x.1.1) = x.1.1 := by
    rintro ⟨⟨_, _⟩, _, b, _, hbx⟩
    rw [← hbx]
    rfl
  let e₂ : (univ ∩ VW : Set UW) ≃o W :=
    { toFun := fun x ↦
        ⟨ofBaseP1 x.1.1, by
          rcases x.2.2 with ⟨b, hbW, hbx⟩
          rw [← hbx]
          exact hbW⟩
      invFun := fun w ↦
        ⟨⟨DcpoP1.base w.1, ⟨w.1, w.2, le_rfl⟩⟩, trivial, ⟨w.1, w.2, rfl⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact hbase_eq x
      right_inv := fun w ↦ by
        apply Subtype.ext
        rfl
      map_rel_iff' := by
        intro x y
        change ofBaseP1 x.1.1 ≤ ofBaseP1 y.1.1 ↔ x.1.1 ≤ y.1.1
        rw [← DcpoP1.base_le_base_iff, hbase_eq x, hbase_eq y] }
  exact (quasiSober_withScott_iff_of_orderIso (gammaOrderIsoOfOrderIso e₂)).mp hInter₂

/-! ### 3. Theorem 4.11 (`quasiSober_gamma_dcpoP2_of_p1Sober`) -/

/-- **Theorem 4.11** (`arxiv:2609.39246`, lines 1056–1317): If $\Sigma \Gamma P_1$ is sober, then
$\Sigma \Gamma P_2$ is sober. -/
theorem quasiSober_gamma_dcpoP2_of_p1Sober
    (hP1 : QuasiSober (WithScott (Gamma DcpoP1))) :
    QuasiSober (WithScott (Gamma DcpoP2)) :=
  quasiSober_gamma_dcpoP2_of_levelSober fun _ ⟨_, hWsub⟩ hWcl ↦
    quasiSober_gamma_subtype_leLevel_of_p1Sober hP1 hWsub hWcl

end Papers.arxiv_2609_39246
