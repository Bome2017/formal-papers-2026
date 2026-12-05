module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.CoreTreeSetup
public import Papers.arxiv_2609_39246.FactorP2Claims
public import Papers.arxiv_2609_39246.GammaSupportReduction

import Mathlib.Basic.Countable.Basic

/-!
# Level Decomposition and Density for $V_0 \subseteq P_1$ (Theorem 4.9, Subclaims 4.1–4.3)

This module formalizes Subclaims 4.1–4.3 in the proof of Theorem 4.9 of Zhengmao He, "The product
of two Scott sober complete lattices is not always Scott sober" (`arXiv:2609.39246`):

- **Subclaim 4.1** (`isOpen_scott_levelOpenPieceP1`, `isOpen_scott_levelOpenUnionP1`): for every
  Scott-closed subset $S \subseteq B_{\le n_0}$ and $0 \le k \le n_0$, the level piece
  $O_k = (S \setminus \overline{(T_{>k})}_{\Sigma S}) \cap L_k$ is Scott-open in $S$, and hence
  $Y = \bigcup_{k=0}^{n_0} O_k$ is Scott-open in $S$.
- **Subclaim 4.2** (`not_le_of_mem_levelOpenPieceP1_ne`): distinct level pieces $O_k$ and $O_r$
  ($k \neq r$) have no comparable elements ($x \not\le y$).
- **Subclaim 4.3** (`closure_levelOpenUnionP1_eq_univ`): $Y$ is dense in $\Sigma S$, i.e.,
  $\overline{Y}_{\Sigma S} = S$.

## Main declarations

- `Papers.arxiv_2609_39246.baseLeLevelP1`, `Papers.arxiv_2609_39246.tailAboveLevelP1`,
  `Papers.arxiv_2609_39246.regOpenLevelP1`, `Papers.arxiv_2609_39246.levelOpenPieceP1`,
  `Papers.arxiv_2609_39246.levelOpenUnionP1`: level-truncation pieces $O_k$ and their union $Y$.
- `Papers.arxiv_2609_39246.isOpen_scott_levelOpenPieceP1`,
  `Papers.arxiv_2609_39246.isOpen_scott_levelOpenUnionP1`: Subclaim 4.1.
- `Papers.arxiv_2609_39246.not_le_of_mem_levelOpenPieceP1_ne`: Subclaim 4.2.
- `Papers.arxiv_2609_39246.closure_levelOpenUnionP1_eq_univ`: Subclaim 4.3.

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Proof of Theorem 4.9, Claim 4, Subclaims 4.1–4.3 (compiled lines
  721–741).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. Level Pieces `O_k`, Regular-Open Slices `R_k`, and Union `Y` in `DcpoP1` -/

/-- The level-bounded image $B_{\le n_0}$ inside `DcpoP1`. -/
@[expose] def baseLeLevelP1 (n₀ : ℕ) : Set DcpoP1 := DcpoP1.base '' leLevelSetB n₀

/-- Unfolding equation for `baseLeLevelP1`. -/
theorem baseLeLevelP1_def (n₀ : ℕ) : baseLeLevelP1 n₀ = DcpoP1.base '' leLevelSetB n₀ := rfl

@[simp] theorem mem_baseLeLevelP1_iff {n₀ : ℕ} {x : DcpoP1} :
    x ∈ baseLeLevelP1 n₀ ↔ ∃ b : BaseB, b.snd ≤ n₀ ∧ x = DcpoP1.base b := by
  simp only [baseLeLevelP1_def, mem_image, mem_leLevelSetB_iff, eq_comm]

/-- The upper tail $T_{>k} = S \cap \bigcup_{l = k+1}^{n_0} L_l$ inside `DcpoP1`. -/
@[expose] def tailAboveLevelP1 (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) : Set DcpoP1 :=
  S ∩ (DcpoP1.base '' {b : BaseB | k < b.snd ∧ b.snd ≤ n₀})

/-- Unfolding equation for `tailAboveLevelP1`. -/
theorem tailAboveLevelP1_def (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) :
    tailAboveLevelP1 n₀ S k = S ∩ (DcpoP1.base '' {b : BaseB | k < b.snd ∧ b.snd ≤ n₀}) := rfl

@[simp] theorem mem_tailAboveLevelP1_iff {n₀ : ℕ} {S : Set DcpoP1} {k : ℕ} {x : DcpoP1} :
    x ∈ tailAboveLevelP1 n₀ S k ↔
      x ∈ S ∧ ∃ b : BaseB, k < b.snd ∧ b.snd ≤ n₀ ∧ x = DcpoP1.base b := by
  simp only [tailAboveLevelP1_def, mem_inter_iff, mem_image, mem_ofPred_eq, and_assoc, eq_comm]

/-- The open complement $R_k = S \setminus \overline{(T_{>k})}_{\Sigma P_1}$ inside `DcpoP1`. -/
@[expose] def regOpenLevelP1 (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) : Set DcpoP1 :=
  S \ (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k))

/-- Unfolding equation for `regOpenLevelP1`. -/
theorem regOpenLevelP1_def (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) :
    regOpenLevelP1 n₀ S k =
      S \ (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)) := rfl

@[simp] theorem mem_regOpenLevelP1_iff {n₀ : ℕ} {S : Set DcpoP1} {k : ℕ} {x : DcpoP1} :
    x ∈ regOpenLevelP1 n₀ S k ↔
      x ∈ S ∧ WithScott.toScott x ∉ closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k) :=
  Iff.rfl

/-- The level-open piece $O_k = R_k \cap L_k$ inside `DcpoP1`. -/
@[expose] def levelOpenPieceP1 (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) : Set DcpoP1 :=
  regOpenLevelP1 n₀ S k ∩ (DcpoP1.base '' levelSetB k)

/-- Unfolding equation for `levelOpenPieceP1`. -/
theorem levelOpenPieceP1_def (n₀ : ℕ) (S : Set DcpoP1) (k : ℕ) :
    levelOpenPieceP1 n₀ S k = regOpenLevelP1 n₀ S k ∩ (DcpoP1.base '' levelSetB k) := rfl

@[simp] theorem mem_levelOpenPieceP1_iff {n₀ : ℕ} {S : Set DcpoP1} {k : ℕ} {x : DcpoP1} :
    x ∈ levelOpenPieceP1 n₀ S k ↔
      x ∈ regOpenLevelP1 n₀ S k ∧ ∃ b : BaseB, b.snd = k ∧ x = DcpoP1.base b := by
  simp only [levelOpenPieceP1_def, mem_inter_iff, mem_image, mem_levelSetB_iff, eq_comm]

/-- The dense Scott-open union $Y = \bigcup_{k=0}^{n_0} O_k$ inside `DcpoP1`. -/
@[expose] def levelOpenUnionP1 (n₀ : ℕ) (S : Set DcpoP1) : Set DcpoP1 :=
  ⋃ k ∈ Set.Iic n₀, levelOpenPieceP1 n₀ S k

/-- Unfolding equation for `levelOpenUnionP1`. -/
theorem levelOpenUnionP1_def (n₀ : ℕ) (S : Set DcpoP1) :
    levelOpenUnionP1 n₀ S = ⋃ k ∈ Set.Iic n₀, levelOpenPieceP1 n₀ S k := rfl

@[simp] theorem mem_levelOpenUnionP1_iff {n₀ : ℕ} {S : Set DcpoP1} {x : DcpoP1} :
    x ∈ levelOpenUnionP1 n₀ S ↔ ∃ k ≤ n₀, x ∈ levelOpenPieceP1 n₀ S k := by
  simp only [levelOpenUnionP1_def, mem_iUnion, mem_Iic, exists_prop]

/-! ### 2. Subdcpo Structure of `baseLeLevelP1 n₀` and `S` -/

private lemma exists_gt_of_infinite_nat {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    ∃ k ∈ A, N < k := by
  by_contra! hbd
  exact hA ((finite_le_nat N).subset fun k hk ↦ hbd k hk)

private lemma directedSupClosed_baseLeLevelP1 (n₀ : ℕ) {D : Set DcpoP1} (hDne : D.Nonempty)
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

private lemma baseLeLevelP1_isLUB_iff {n₀ : ℕ} {D : Set (baseLeLevelP1 n₀)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : baseLeLevelP1 n₀} :
    IsLUB D u ↔ IsLUB ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) '' D) u.1 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have hv_mem : v ∈ baseLeLevelP1 n₀ :=
      directedSupClosed_baseLeLevelP1 n₀ (hDne.image Subtype.val)
        (directedOn_image.mpr hDdir) hv (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    have huv : u = ⟨v, hv_mem⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
      fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    simpa [huv] using hv
  · intro hu'
    refine ⟨fun d hd ↦ hu'.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

private lemma isLowerSet_S_of_baseLe {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {x y : DcpoP1} (hyx : y ≤ x) (hxS : x ∈ S) (hyBase : y ∈ Set.range DcpoP1.base) : y ∈ S := by
  obtain ⟨bx, hbx, rfl⟩ := mem_baseLeLevelP1_iff.mp (hSsub hxS)
  obtain ⟨by_, rfl⟩ := hyBase
  have hby : by_.snd ≤ n₀ := (BaseB.snd_le_of_le hyx).trans hbx
  have hlow := (isClosed_withScott_iff.mp hScl).1
  exact @hlow ⟨DcpoP1.base bx, hSsub hxS⟩
    ⟨DcpoP1.base by_, mem_baseLeLevelP1_iff.mpr ⟨by_, hby, rfl⟩⟩ hyx hxS

private lemma directedSupClosed_S {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {D : Set DcpoP1} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D)
    {u : DcpoP1} (hu : IsLUB D u) (hDsub : D ⊆ S) : u ∈ S := by
  have huBase : u ∈ baseLeLevelP1 n₀ :=
    directedSupClosed_baseLeLevelP1 n₀ hDne hDdir hu (hDsub.trans hSsub)
  let D' : Set (baseLeLevelP1 n₀) := {d : baseLeLevelP1 n₀ | d.1 ∈ D}
  have hD'ne : D'.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hDne
    exact ⟨⟨d₀, hSsub (hDsub hd₀)⟩, hd₀⟩
  have hD'dir : DirectedOn (· ≤ ·) D' := fun d₁ hd₁ d₂ hd₂ ↦ by
    obtain ⟨c, hcD, h₁, h₂⟩ := hDdir d₁.1 hd₁ d₂.1 hd₂
    exact ⟨⟨c, hSsub (hDsub hcD)⟩, hcD, h₁, h₂⟩
  have hD'eq : (Subtype.val : baseLeLevelP1 n₀ → DcpoP1) '' D' = D := by
    ext x
    exact ⟨by rintro ⟨d, hd, rfl⟩; exact hd, fun hx ↦ ⟨⟨x, hSsub (hDsub hx)⟩, hx, rfl⟩⟩
  have hD'lub : IsLUB D' ⟨u, huBase⟩ :=
    (baseLeLevelP1_isLUB_iff hD'ne hD'dir).mpr (hD'eq.symm ▸ hu)
  exact (isClosed_withScott_iff.mp hScl).2 hD'ne hD'dir hD'lub fun _ hd ↦ hDsub hd

private lemma subtypeS_isLUB_iff {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {D : Set S} (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) {u : S} :
    IsLUB D u ↔ IsLUB ((Subtype.val : S → DcpoP1) '' D) u.1 := by
  constructor
  · intro hu
    obtain ⟨v, hv⟩ := Order.IsDirectedComplete.exists_isLUB (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir)
    have hvS : v ∈ S := directedSupClosed_S hSsub hScl (hDne.image Subtype.val)
      (directedOn_image.mpr hDdir) hv (by rintro _ ⟨d, _, rfl⟩; exact d.2)
    have huv : u = ⟨v, hvS⟩ := hu.unique ⟨fun d hd ↦ hv.1 ⟨d, hd, rfl⟩,
      fun b hb ↦ hv.2 (by rintro _ ⟨d, hd, rfl⟩; exact hb hd)⟩
    simpa [huv] using hv
  · intro hu'
    refine ⟨fun d hd ↦ hu'.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu'.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩
    exact hb hd

private lemma isClosed_withScott_preimage_S_of_isClosed {n₀ : ℕ} {S : Set DcpoP1}
    (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    {K : Set DcpoP1} (hK : IsClosed (WithScott.ofScott ⁻¹' K)) :
    IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : S → DcpoP1) ⁻¹' K)) := by
  rw [isClosed_withScott_iff]
  refine ⟨fun _ _ hxy hx ↦ (isClosed_withScott_iff.mp hK).1 hxy hx, ?_⟩
  intro D hDne hDdir u hu hDsub
  have hu' : IsLUB ((Subtype.val : S → DcpoP1) '' D) u.1 :=
    (subtypeS_isLUB_iff hSsub hScl hDne hDdir).mp hu
  exact (isClosed_withScott_iff.mp hK).2 (hDne.image Subtype.val) (directedOn_image.mpr hDdir)
    hu' (by rintro _ ⟨d, hd, rfl⟩; exact hDsub hd)

/-! ### 3. Subclaims 4.1, 4.2, and 4.3 -/

private def belowLevelP1 (k : ℕ) : Set DcpoP1 := DcpoP1.base '' {b : BaseB | b.snd < k}

private lemma isClosed_withScott_preimage_S_belowLevelP1 {n₀ : ℕ} {S : Set DcpoP1}
    (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    (k : ℕ) :
    IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : S → DcpoP1) ⁻¹' belowLevelP1 k)) := by
  rw [isClosed_withScott_iff]
  refine ⟨?_, ?_⟩
  · rintro x y hyx ⟨bx, hbxk, hxeq⟩
    obtain ⟨by_, _, hyeq⟩ := mem_baseLeLevelP1_iff.mp (hSsub y.2)
    have hle : by_ ≤ bx := by
      rw [← DcpoP1.base_le_base_iff, ← hyeq]
      exact hxeq ▸ hyx
    exact ⟨by_, (BaseB.snd_le_of_le hle).trans_lt hbxk, hyeq.symm⟩
  · intro D hDne hDdir u hu hDsub
    by_cases hg : ∃ g, IsGreatest D g
    · obtain ⟨g, hgt⟩ := hg
      exact (hu.unique hgt.isLUB) ▸ hDsub hgt.1
    · let D' : Set DcpoP1 := (Subtype.val : S → DcpoP1) '' D
      have hD'ne : D'.Nonempty := hDne.image Subtype.val
      have hD'dir : DirectedOn (· ≤ ·) D' := directedOn_image.mpr hDdir
      have hD'nog : ¬ ∃ g, IsGreatest D' g := by
        rintro ⟨g, ⟨d, hdD, rfl⟩, hgmax⟩
        exact hg ⟨d, hdD, fun x hx ↦ hgmax ⟨x, hx, rfl⟩⟩
      have hu' : IsLUB D' u.1 := (subtypeS_isLUB_iff hSsub hScl hDne hDdir).mp hu
      rcases directedOn_no_greatest_p1 hD'ne hD'dir hD'nog with
        ⟨D_B, m, r, hDBne, hDBdir, hD'eq, hDB_lub, hD'lub⟩ | ⟨_, _, _, htop_lub, _⟩
      · have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
          rintro ⟨g, hgD, hgmax⟩
          refine hD'nog ⟨DcpoP1.base g, hD'eq ▸ mem_image_of_mem DcpoP1.base hgD, ?_⟩
          intro x hx
          rw [hD'eq] at hx
          obtain ⟨b, hbD, rfl⟩ := hx
          exact hgmax hbD
        obtain ⟨m', r', _, hcases, hDB_lub', _⟩ :=
          directedOn_no_greatest_baseB hDBne hDBdir hDBnog
        obtain ⟨rfl, rfl⟩ := (BaseB.topAt_inj.mp (hDB_lub.unique hDB_lub')).symm
        obtain ⟨d₀, hd₀⟩ := hDne
        obtain ⟨b₀, hb₀k, hd₀eq⟩ := hDsub hd₀
        have hb₀DB : b₀ ∈ D_B := by
          have hd₀' : DcpoP1.base b₀ ∈ DcpoP1.base '' D_B := hD'eq ▸ ⟨d₀, hd₀, hd₀eq.symm⟩
          rcases hd₀' with ⟨b, hbD, hbeq⟩
          exact DcpoP1.base.inj hbeq ▸ hbD
        have hb₀_snd : b₀.snd = r := by
          rcases hcases with ⟨h1, _⟩ | ⟨h1, _, _⟩
          · obtain ⟨j, rfl⟩ := h1 b₀ hb₀DB; rfl
          · obtain ⟨w, rfl⟩ := h1 b₀ hb₀DB; rfl
        have hueq : u.1 = DcpoP1.base (BaseB.topAt m r) := hu'.unique hD'lub
        have hlt : (BaseB.topAt m r).snd < k := by
          rw [BaseB.snd_topAt, ← hb₀_snd]
          exact hb₀k
        exact ⟨BaseB.topAt m r, hlt, hueq.symm⟩
      · exfalso
        have hutop : u.1 = DcpoP1.top := hu'.unique htop_lub
        obtain ⟨b, _, hub⟩ := mem_baseLeLevelP1_iff.mp (hSsub u.2)
        rw [hutop] at hub
        cases hub

private lemma preimage_S_levelOpenPieceP1_eq {n₀ : ℕ} {S : Set DcpoP1}
    (hSsub : S ⊆ baseLeLevelP1 n₀) (k : ℕ) :
    (Subtype.val : S → DcpoP1) ⁻¹' levelOpenPieceP1 n₀ S k =
      ((Subtype.val : S → DcpoP1) ⁻¹'
        (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)))ᶜ ∩
        ((Subtype.val : S → DcpoP1) ⁻¹' belowLevelP1 k)ᶜ := by
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_inter_iff, mem_levelOpenPieceP1_iff,
    mem_regOpenLevelP1_iff, belowLevelP1, mem_image, mem_ofPred_eq]
  refine ⟨fun ⟨⟨_, hnotcl⟩, b, hbk, hxeq⟩ ↦ ⟨hnotcl, ?_⟩, fun ⟨hnotcl, hnotlt⟩ ↦ ?_⟩
  · rintro ⟨b', hb'k, hxeq'⟩
    have hbb' : b' = b := DcpoP1.base.inj (hxeq'.trans hxeq)
    subst hbb'
    exact absurd hb'k (by omega)
  · obtain ⟨b, hbn₀, hxeq⟩ := mem_baseLeLevelP1_iff.mp (hSsub x.2)
    have hnotgt : ¬ (k < b.snd) := fun hgt ↦
      hnotcl (subset_closure ⟨x.1, mem_tailAboveLevelP1_iff.mpr ⟨x.2, b, hgt, hbn₀, hxeq⟩, rfl⟩)
    have hnotlt' : ¬ (b.snd < k) := fun hlt ↦ hnotlt ⟨b, hlt, hxeq.symm⟩
    exact ⟨⟨x.2, hnotcl⟩, b, by omega, hxeq⟩

/-- **Subclaim 4.1 (part 1)** (`arxiv:2609.39246`, line 726): for each `k ≤ n₀`, the level piece
`O_k` is Scott-open in `S`. -/
theorem isOpen_scott_levelOpenPieceP1 {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S)))
    (k : ℕ) :
    IsOpen[scott S univ] ((Subtype.val : S → DcpoP1) ⁻¹' levelOpenPieceP1 n₀ S k) := by
  rw [preimage_S_levelOpenPieceP1_eq hSsub k]
  let _ : TopologicalSpace S := scott S univ
  have hcl1 : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : S → DcpoP1) ⁻¹'
      (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)))) :=
    isClosed_withScott_preimage_S_of_isClosed hSsub hScl isClosed_closure
  have hcl2 : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : S → DcpoP1) ⁻¹' belowLevelP1 k)) :=
    isClosed_withScott_preimage_S_belowLevelP1 hSsub hScl k
  exact (isOpen_compl_iff.mpr hcl1).inter (isOpen_compl_iff.mpr hcl2)

/-- **Subclaim 4.1 (part 2)** (`arxiv:2609.39246`, line 726): the union `Y = ⋃ k ≤ n₀, O_k` is
Scott-open in `S`. -/
theorem isOpen_scott_levelOpenUnionP1 {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S))) :
    IsOpen[scott S univ] ((Subtype.val : S → DcpoP1) ⁻¹' levelOpenUnionP1 n₀ S) := by
  let _ : TopologicalSpace S := scott S univ
  have heq : (Subtype.val : S → DcpoP1) ⁻¹' levelOpenUnionP1 n₀ S =
      ⋃ k ∈ Set.Iic n₀, (Subtype.val : S → DcpoP1) ⁻¹' levelOpenPieceP1 n₀ S k := by
    ext x
    simp [levelOpenUnionP1_def]
  rw [heq]
  exact isOpen_biUnion fun k _ ↦ isOpen_scott_levelOpenPieceP1 hSsub hScl k

/-- **Subclaim 4.2** (`arxiv:2609.39246`, line 733): elements belonging to distinct level pieces
`O_k` and `O_r` (`k ≠ r`) are order-incomparable (`¬ x ≤ y`). -/
theorem not_le_of_mem_levelOpenPieceP1_ne {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    {k r : ℕ} {x y : DcpoP1}
    (hx : x ∈ levelOpenPieceP1 n₀ S k) (hy : y ∈ levelOpenPieceP1 n₀ S r) (hne : k ≠ r) :
    ¬ (x ≤ y) := by
  intro hxy
  obtain ⟨⟨_, hnotcl⟩, bx, hbxk, rfl⟩ := mem_levelOpenPieceP1_iff.mp hx
  obtain ⟨⟨hyS, _⟩, by_, hbyr, rfl⟩ := mem_levelOpenPieceP1_iff.mp hy
  have hle : bx ≤ by_ := (DcpoP1.base_le_base_iff bx by_).mp hxy
  have hkr : k < r := Nat.lt_of_le_of_ne (hbxk ▸ hbyr ▸ BaseB.snd_le_of_le hle) hne
  obtain ⟨b', hb'n₀, hb'eq⟩ := mem_baseLeLevelP1_iff.mp (hSsub hyS)
  have hbyn₀ : by_.snd ≤ n₀ := (DcpoP1.base.inj hb'eq) ▸ hb'n₀
  have hy_tail : DcpoP1.base by_ ∈ tailAboveLevelP1 n₀ S k :=
    mem_tailAboveLevelP1_iff.mpr ⟨hyS, by_, hbyr ▸ hkr, hbyn₀, rfl⟩
  have hcl : IsClosed (closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)) :=
    @isClosed_closure (WithScott DcpoP1) _ _
  have hlow : IsLowerSet
      (WithScott.toScott ⁻¹' closure (WithScott.toScott '' tailAboveLevelP1 n₀ S k)) :=
    (isClosed_withScott_iff.mp hcl).1
  exact hnotcl (hlow hxy
    (subset_closure (s := WithScott.toScott '' tailAboveLevelP1 n₀ S k)
      ⟨DcpoP1.base by_, hy_tail, rfl⟩))

/-- **Subclaim 4.3** (`arxiv:2609.39246`, line 737): `Y = ⋃ k ≤ n₀, O_k` is dense in
`WithScott S`. -/
theorem closure_levelOpenUnionP1_eq_univ {n₀ : ℕ} {S : Set DcpoP1} (hSsub : S ⊆ baseLeLevelP1 n₀)
    (hScl : IsClosed (WithScott.ofScott ⁻¹' ((Subtype.val : baseLeLevelP1 n₀ → DcpoP1) ⁻¹' S))) :
    closure (WithScott.toScott '' ((Subtype.val : S → DcpoP1) ⁻¹' levelOpenUnionP1 n₀ S)) =
      univ := by
  ext z
  simp only [mem_univ, iff_true, mem_closure_iff]
  intro G hGopen hzG
  let _ : TopologicalSpace S := scott S univ
  let Q : Set ℕ := {q ∈ Set.Iic n₀ | ∃ x : S, WithScott.toScott x ∈ G ∧
    x.1 ∈ DcpoP1.base '' levelSetB q}
  have hQfin : Q.Finite := (finite_le_nat n₀).subset fun _ hq ↦ hq.1
  have hQne : Q.Nonempty := by
    obtain ⟨b₀, hb₀n₀, hxeq⟩ := mem_baseLeLevelP1_iff.mp (hSsub (WithScott.ofScott z).2)
    exact ⟨b₀.snd, hb₀n₀, WithScott.ofScott z, hzG, ⟨b₀, rfl, hxeq.symm⟩⟩
  obtain ⟨p, hpQ, hpmax⟩ := exists_max_image Q id hQfin hQne
  obtain ⟨hpn₀, xp, hxpG, b_p, hbp_eq, hxp_eq⟩ := hpQ
  let K_S : Set (WithScott S) :=
    closure (WithScott.toScott '' ((Subtype.val : S → DcpoP1) ⁻¹' tailAboveLevelP1 n₀ S p))
  have hKS_sub : K_S ⊆ Gᶜ := by
    refine closure_minimal ?_ (isClosed_compl_iff.mpr hGopen)
    rintro _ ⟨x, hxtail, rfl⟩ hxG
    obtain ⟨_, b, hpb, hbn₀, hxeq⟩ := mem_tailAboveLevelP1_iff.mp hxtail
    have hbQ : b.snd ∈ Q := ⟨hbn₀, x, hxG, ⟨b, rfl, hxeq.symm⟩⟩
    exact hpb.not_ge (hpmax b.snd hbQ)
  let K_B : Set BaseB := {b : BaseB | ∃ s : S, s.1 = DcpoP1.base b ∧ WithScott.toScott s ∈ K_S}
  have hKB_low : IsLowerSet K_B := by
    rintro b₂ b₁ h₁₂ ⟨s₂, hs₂, hs₂K⟩
    have hb₁S : DcpoP1.base b₁ ∈ S :=
      isLowerSet_S_of_baseLe hSsub hScl
        (hs₂ ▸ (DcpoP1.base_le_base_iff b₁ b₂).mpr h₁₂) s₂.2 ⟨b₁, rfl⟩
    let s₁ : S := ⟨DcpoP1.base b₁, hb₁S⟩
    have hs₁₂ : s₁ ≤ s₂ := by
      change DcpoP1.base b₁ ≤ s₂.1
      rw [hs₂]
      exact (DcpoP1.base_le_base_iff b₁ b₂).mpr h₁₂
    have hKS_cl : IsClosed K_S := isClosed_closure
    exact ⟨s₁, rfl, IsScott.isLowerSet_of_isClosed hKS_cl hs₁₂ hs₂K⟩
  have hKB_cl : IsClosed (WithScott.ofScott ⁻¹' K_B) := by
    rw [isClosed_withScott_iff]
    refine ⟨hKB_low, ?_⟩
    intro D_B hDBne hDBdir u_B hu_B hDBsub
    let D' : Set S := {s : S | ∃ b ∈ D_B, s.1 = DcpoP1.base b}
    have hD'ne : D'.Nonempty := by
      obtain ⟨b₀, hb₀⟩ := hDBne
      obtain ⟨s₀, hs₀, _⟩ := hDBsub hb₀
      exact ⟨s₀, b₀, hb₀, hs₀⟩
    have hD'dir : DirectedOn (· ≤ ·) D' := fun s₁ ⟨b₁, hb₁, hs₁⟩ s₂ ⟨b₂, hb₂, hs₂⟩ ↦ by
      obtain ⟨b₃, hb₃, h₁₃, h₂₃⟩ := hDBdir b₁ hb₁ b₂ hb₂
      obtain ⟨s₃, hs₃, _⟩ := hDBsub hb₃
      refine ⟨s₃, ⟨b₃, hb₃, hs₃⟩, ?_, ?_⟩
      · change s₁.1 ≤ s₃.1; rw [hs₁, hs₃]; exact (DcpoP1.base_le_base_iff b₁ b₃).mpr h₁₃
      · change s₂.1 ≤ s₃.1; rw [hs₂, hs₃]; exact (DcpoP1.base_le_base_iff b₂ b₃).mpr h₂₃
    have hD'img : (Subtype.val : S → DcpoP1) '' D' = DcpoP1.base '' D_B := by
      ext x
      exact ⟨by rintro ⟨s, ⟨b, hb, hs⟩, rfl⟩; exact ⟨b, hb, hs.symm⟩,
        by rintro ⟨b, hb, rfl⟩; obtain ⟨s, hs, _⟩ := hDBsub hb; exact ⟨s, ⟨b, hb, hs⟩, hs⟩⟩
    have hD'_lub_P1 : IsLUB ((Subtype.val : S → DcpoP1) '' D') (DcpoP1.base u_B) :=
      hD'img ▸ (base_isLUB_iff hDBne).mpr hu_B
    have hu_S : DcpoP1.base u_B ∈ S :=
      directedSupClosed_S hSsub hScl (hD'ne.image Subtype.val)
        (directedOn_image.mpr hD'dir) hD'_lub_P1 (by rintro _ ⟨s, _, rfl⟩; exact s.2)
    let su : S := ⟨DcpoP1.base u_B, hu_S⟩
    have hsu_lub : IsLUB D' su := (subtypeS_isLUB_iff hSsub hScl hD'ne hD'dir).mpr hD'_lub_P1
    have hD'K : D' ⊆ WithScott.toScott ⁻¹' K_S := by
      rintro s ⟨b, hb, hs⟩
      obtain ⟨s', hs', hs'K⟩ := hDBsub hb
      exact (Subtype.ext (hs.trans hs'.symm) : s = s') ▸ hs'K
    have hKS_cl : IsClosed K_S := isClosed_closure
    exact ⟨su, rfl, (isClosed_withScott_iff.mp hKS_cl).2 hD'ne hD'dir hsu_lub hD'K⟩
  let N_P1 : Set DcpoP1 :=
    {x : DcpoP1 | (∃ (h : ℕ → ℕ) (n : ℕ), (∃ m ≥ n, BaseB.topAt (h m) m ∈ K_B) ∧
      x = .chain h n) ∨ ∃ b ∈ K_B, x = DcpoP1.base b}
  have hNP1_cl : IsClosed (WithScott.ofScott ⁻¹' N_P1) := by
    rw [isClosed_withScott_iff]
    refine ⟨?_, ?_⟩
    · rintro x y hyx (⟨h, n, ⟨m, hnm, hmK⟩, rfl⟩ | ⟨b, hbK, rfl⟩)
      · cases y with
        | chain h' n' =>
          obtain ⟨hh', hn'n⟩ := hyx
          rw [hh']
          exact Or.inl ⟨h, n', ⟨m, hn'n.trans hnm, hmK⟩, rfl⟩
        | base _ => exact absurd hyx (DcpoP1.not_base_le_chain _ _ _)
        | top => exact absurd hyx (DcpoP1.not_top_le_chain _ _)
      · cases y with
        | chain h n =>
          obtain ⟨m, hnm, rfl⟩ := hyx
          exact Or.inl ⟨h, n, ⟨m, hnm, hbK⟩, rfl⟩
        | base b' =>
          exact Or.inr ⟨b', hKB_low ((DcpoP1.base_le_base_iff b' b).mp hyx) hbK, rfl⟩
        | top => exact absurd hyx (DcpoP1.not_top_le_base _)
    · intro D hDne hDdir u hu hDsub
      by_cases hg : ∃ g, IsGreatest D g
      · obtain ⟨g, hgt⟩ := hg
        exact hu.unique hgt.isLUB ▸ hDsub hgt.1
      · rcases directedOn_no_greatest_p1 hDne hDdir hg with
          ⟨D_B, m, r, hDBne, _, hD_eq, hDB_lub, hD_lub⟩ | ⟨h, _, hSinf, _, _⟩
        · have hDBK : D_B ⊆ K_B := by
            intro b hb
            rcases hDsub (hD_eq ▸ mem_image_of_mem DcpoP1.base hb) with
              ⟨_, _, _, hchain⟩ | ⟨b', hb'K, hbeq⟩
            · cases hchain
            · exact DcpoP1.base.inj hbeq ▸ hb'K
          have htopK : BaseB.topAt m r ∈ K_B :=
            (isClosed_withScott_iff.mp hKB_cl).2 hDBne
              (fun b₁ hb₁ b₂ hb₂ ↦ by
                obtain ⟨w, hw, h₁, h₂⟩ := hDdir (DcpoP1.base b₁)
                  (hD_eq ▸ mem_image_of_mem DcpoP1.base hb₁)
                  (DcpoP1.base b₂) (hD_eq ▸ mem_image_of_mem DcpoP1.base hb₂)
                rw [hD_eq] at hw
                rcases hw with ⟨bw, hbw, rfl⟩
                exact ⟨bw, hbw, h₁, h₂⟩)
              hDB_lub hDBK
          exact hu.unique hD_lub ▸ Or.inr ⟨BaseB.topAt m r, htopK, rfl⟩
        · exfalso
          obtain ⟨n, hnS, hngt⟩ := exists_gt_of_infinite_nat hSinf n₀
          rcases hDsub hnS with ⟨h', n', ⟨m, hnm, s_m, hsm_eq, _⟩, hchain⟩ | ⟨_, _, hbase⟩
          · injection hchain with hh hn_eq
            subst hh hn_eq
            obtain ⟨b_m, hbm_le, hsm_base⟩ := mem_baseLeLevelP1_iff.mp (hSsub s_m.2)
            have hmeq : BaseB.topAt (h m) m = b_m :=
              DcpoP1.base.inj (hsm_eq.symm.trans hsm_base)
            have hm_le : m ≤ n₀ := by
              rw [← BaseB.snd_topAt (h m) m, hmeq]
              exact hbm_le
            omega
          · cases hbase
  have htail_NP1 : WithScott.toScott '' tailAboveLevelP1 n₀ S p ⊆
      WithScott.ofScott ⁻¹' N_P1 := by
    rintro _ ⟨x, hxtail, rfl⟩
    obtain ⟨hxS, b, _, _, hxeq⟩ := mem_tailAboveLevelP1_iff.mp hxtail
    exact Or.inr ⟨b, ⟨⟨x, hxS⟩, hxeq, subset_closure ⟨⟨x, hxS⟩, hxtail, rfl⟩⟩, hxeq⟩
  have hcl_NP1 := closure_minimal htail_NP1 hNP1_cl
  have hxp_piece : xp.1 ∈ levelOpenPieceP1 n₀ S p := by
    refine mem_levelOpenPieceP1_iff.mpr ⟨⟨xp.2, fun hxp_cl ↦ ?_⟩, b_p, hbp_eq, hxp_eq.symm⟩
    rcases hcl_NP1 hxp_cl with ⟨_, _, _, hchain⟩ | ⟨b', hb'K, hbase⟩
    · rw [← hxp_eq] at hchain
      cases hchain
    · have hb'eq : b' = b_p := DcpoP1.base.inj (hbase.symm.trans hxp_eq.symm)
      subst hb'eq
      obtain ⟨s', hs', hs'K⟩ := hb'K
      exact hKS_sub ((Subtype.ext (hs'.trans hxp_eq) : s' = xp) ▸ hs'K) hxpG
  have hxp_union : xp ∈ (Subtype.val : S → DcpoP1) ⁻¹' levelOpenUnionP1 n₀ S :=
    mem_levelOpenUnionP1_iff.mpr ⟨p, hpn₀, hxp_piece⟩
  exact ⟨WithScott.toScott xp, hxpG, ⟨xp, hxp_union, rfl⟩⟩

end Papers.arxiv_2609_39246
