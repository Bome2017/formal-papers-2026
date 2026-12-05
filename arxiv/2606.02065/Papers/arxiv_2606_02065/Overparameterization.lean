module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas van der Jagt, Geurt Jongbloed,
   Martina Vittorietti, "Inverting Poisson-Laguerre tessellations", arXiv:2606.02065 (v1),
   https://arxiv.org/abs/2606.02065. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02065.OverparameterizationRigidity
public import Papers.arxiv_2606_02065.OverparameterizationCounterexample
public import Papers.arxiv_2606_02065.OverparameterizationBounded

/-! # Overparameterization Characterization of Laguerre Tessellations

Formalization of Section 3 of `arXiv:2606.02065v1`, combining geometric foundations
(`OverparameterizationGeometry`), facet rigidity and 2-site graph connectedness
(`OverparameterizationConnectedness`), shared affine rigidity (`OverparameterizationRigidity`),
the `+`-sign counterexample (`OverparameterizationCounterexample`), and the Remark 3
bounded-domain characterization (`OverparameterizationBounded`) with:
- Lemma 1 (`overparameterization_laguerre_easy_set`, `overparameterization_laguerre_easy`) and
  Remarks 1–2 / Figure 1 (`overparameterization_laguerre_easy_shifted`,
  `fig1_overparameterization_witness`),
- Step 5 (constancy of `edgeScale` across every vertex star via 2D boundary sector traversal)
  and repaired Theorem 2 (`overparameterization_laguerre_hard`,
  `overparameterization_laguerre_hard_indexed`).

## Main declarations
- `overparameterization_laguerre_easy_set`, `overparameterization_laguerre_easy`,
  `overparameterization_laguerre_easy_shifted`, `fig1_overparameterization_witness`
- `overparameterization_laguerre_hard`, `overparameterization_laguerre_hard_indexed`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3
(`\label{section_overparameterization_laguerre}`, `\label{overparameterization_laguerre_easy}`,
`\label{overparameterization_laguerre_hard}`, Remarks 1–3, Figure 1). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section LemmaOneAndRemarks

/-- Forward invariance of Laguerre diagrams and individual cells under `Metric.laguerreTransform`
for `0 < lam` (`main.tex` Lemma 1, set formulation). -/
theorem overparameterization_laguerre_easy_set {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) {lam : ℝ} (hlam : 0 < lam)
    (c : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    let T := Metric.laguerreTransform lam c z
    Metric.laguerreDiagram (T '' S) = Metric.laguerreDiagram S ∧
      ∀ p ∈ S, Metric.laguerreCell (T '' S) (T p) = Metric.laguerreCell S p :=
  ⟨Metric.laguerreDiagram_image_laguerreTransform hlam c z S,
    fun p _ ↦ Metric.laguerreCell_image_laguerreTransform hlam c z S p⟩

/-- Forward invariance of Laguerre diagrams and cells for an `I ⊆ ℕ`-indexed site family
(`main.tex:247–254`, Lemma 1). -/
theorem overparameterization_laguerre_easy {d : ℕ} (I : Set ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (h : ℕ → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (c : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    let x' : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦ lam • x i + c
    let h' : ℕ → ℝ := fun i ↦
      lam * h i - lam * (lam - 1) * ‖x i‖ ^ 2 - 2 * lam * ⟪x i, c⟫ + z
    let φ : Set (EuclideanSpace ℝ (Fin d) × ℝ) := (fun i ↦ (x i, h i)) '' I
    let ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ) := (fun i ↦ (x' i, h' i)) '' I
    Metric.laguerreDiagram φ = Metric.laguerreDiagram ψ ∧
      ∀ i ∈ I, Metric.laguerreCell φ (x i, h i) = Metric.laguerreCell ψ (x' i, h' i) := by
  intro x' h' φ ψ
  have hψ : ψ = Metric.laguerreTransform lam c z '' φ := by
    ext q
    simp only [ψ, φ, mem_image, exists_exists_and_eq_and]
    rfl
  rw [hψ]
  exact ⟨(Metric.laguerreDiagram_image_laguerreTransform hlam c z φ).symm,
    fun i _ ↦ (Metric.laguerreCell_image_laguerreTransform hlam c z φ (x i, h i)).symm⟩

/-- Shifted-center reformulation of Lemma 1 for `lam ≠ 1` (`main.tex:272–279`, Remark 1). -/
theorem overparameterization_laguerre_easy_shifted {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d) × ℝ)) {lam : ℝ} (hlam : 0 < lam) (hne : lam ≠ 1)
    (c : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    let c' : EuclideanSpace ℝ (Fin d) := (1 - lam)⁻¹ • c
    let z' : ℝ := z + lam * (lam - 1) * ‖c'‖ ^ 2
    let T' : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
      fun p ↦ (lam • (p.1 - c') + c', lam * p.2 - lam * (lam - 1) * ‖p.1 - c'‖ ^ 2 + z')
    (∀ x : EuclideanSpace ℝ (Fin d), lam • (x - c') + c' = lam • x + c) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (h : ℝ),
        lam * h - lam * (lam - 1) * ‖x - c'‖ ^ 2 + z' =
          lam * h - lam * (lam - 1) * ‖x‖ ^ 2 - 2 * lam * ⟪x, c⟫ + z) ∧
      T' '' S = Metric.laguerreTransform lam c z '' S ∧
      Metric.laguerreDiagram (T' '' S) = Metric.laguerreDiagram S := by
  intro c' z' T'
  have h1m : 1 - lam ≠ 0 := sub_ne_zero.mpr hne.symm
  have hx_eq : ∀ x : EuclideanSpace ℝ (Fin d), lam • (x - c') + c' = lam • x + c := by
    intro x
    calc lam • (x - c') + c' = lam • x + (1 - lam) • c' := by module
      _ = lam • x + c := by simp [c', smul_smul, mul_inv_cancel₀ h1m]
  have hh_eq : ∀ (x : EuclideanSpace ℝ (Fin d)) (h : ℝ),
      lam * h - lam * (lam - 1) * ‖x - c'‖ ^ 2 + z' =
        lam * h - lam * (lam - 1) * ‖x‖ ^ 2 - 2 * lam * ⟪x, c⟫ + z := by
    intro x h
    have hcoeff : (lam - 1) * (1 - lam)⁻¹ = -1 := by
      rw [show lam - 1 = -(1 - lam) by ring, neg_mul, mul_inv_cancel₀ h1m]
    rw [norm_sub_sq_real]
    simp only [z', c', real_inner_smul_right]
    linear_combination 2 * lam * ⟪x, c⟫ * hcoeff
  have hT : T' = Metric.laguerreTransform lam c z := by
    funext p
    exact Prod.ext (hx_eq p.1) (hh_eq p.1 p.2)
  refine ⟨hx_eq, hh_eq, by rw [hT], ?_⟩
  rw [hT]
  exact Metric.laguerreDiagram_image_laguerreTransform hlam c z S

private lemma plane_norm_sq {x : EuclideanSpace ℝ (Fin 2)} :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Concrete non-degenerate planar witness for Lemma 1 and Remarks 1–2 / Figure 1
(`main.tex:272–283`): a 4-site weighted configuration `φ` in `ℝ²` and its contracted
equivalent `ψ` under `(λ = 1/2, c = (1, 1), z = 1)` satisfy `φ ≠ ψ`, share the same
Laguerre diagram, and have nonempty cells for all sites. -/
theorem fig1_overparameterization_witness :
    let φ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      {(!₂[0, 0], 0), (!₂[2, 0], 0), (!₂[0, 2], 1 / 2), (!₂[2, 2], 0)}
    let c : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let ψ := Metric.laguerreTransform (1 / 2) c 1 '' φ
    let c' : EuclideanSpace ℝ (Fin 2) := (1 - (1 / 2 : ℝ))⁻¹ • c
    let z' : ℝ := 1 + (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * ‖c'‖ ^ 2
    φ ≠ ψ ∧
      ψ = (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        ((1 / 2 : ℝ) • (p.1 - c') + c',
          (1 / 2 : ℝ) * p.2 - (1 / 2 : ℝ) * ((1 / 2 : ℝ) - 1) * ‖p.1 - c'‖ ^ 2 + z')) '' φ ∧
      Metric.laguerreDiagram ψ = Metric.laguerreDiagram φ ∧
      (∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty) ∧
      (∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty) := by
  intro φ c ψ c' z'
  have hsh := overparameterization_laguerre_easy_shifted φ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≠ 1) c 1
  have hne : φ ≠ ψ := by
    intro heq
    have h0 : (!₂[0, 0], (0 : ℝ)) ∈ ψ := heq ▸ by simp [φ]
    rcases h0 with ⟨p, hp, hp1_eq⟩
    have hp1 : (1 / 2 : ℝ) • p.1 + c = !₂[0, 0] := congrArg Prod.fst hp1_eq
    have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hp1
    dsimp only [φ, mem_insert_iff, mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      norm_num [c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcoord
  have hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty := by
    intro p hp
    refine ⟨p.1, fun q hq ↦ ?_⟩
    rw [Metric.laguerreWeightPower_self]
    dsimp only [φ, mem_insert_iff, mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
      simp [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply] <;> norm_num
  refine ⟨hne, hsh.2.2.1.symm, Metric.laguerreDiagram_image_laguerreTransform (by norm_num) c 1 φ,
    hφ_ne, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  rw [Metric.laguerreCell_image_laguerreTransform (by norm_num)]
  exact hφ_ne p hp

end LemmaOneAndRemarks

section StepFiveAndTheoremOne

private lemma edgeScale_eq_of_twoSiteAdj_same_center {d : ℕ} (hd : 2 ≤ d)
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    (hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty)
    (f : φ ≃ ψ) (hf : ∀ p : φ, Metric.laguerreCell φ p.1 = Metric.laguerreCell ψ (f p).1)
    {a b c : φ} (hab : TwoSiteAdj φ a b) (hac : TwoSiteAdj φ a c) :
    edgeScale f a b = edgeScale f a c := by
  classical
  by_cases hbc : b = c
  · subst hbc; rfl
  have hφ_inj : Set.InjOn Prod.fst φ := injOn_fst_of_nonempty_laguerreCell hφ_ne
  obtain ⟨y₁, δ₁, hδ₁, hy₁a, hy₁b, h₁ba, h₁bb⟩ :=
    ball_subset_laguerreHalfSpace_equiv_of_twoSiteAdj hφ_reg hab
  obtain ⟨y₂, δ₂, hδ₂, hy₂a, hy₂c, h₂ba, h₂bb⟩ :=
    ball_subset_laguerreHalfSpace_equiv_of_twoSiteAdj hφ_reg hac
  rw [twoSiteAdj_def] at hab hac
  obtain ⟨R₀, hR₀⟩ := (isBounded_laguerreCell_of_isRegularSiteSet hφ_reg a.1).subset_closedBall 0
  let R : ℝ := max R₀ 1 + 1
  have hR_ball : Metric.laguerreCell φ a.1 ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R :=
    fun y hy ↦ by
      have hy0 : dist y 0 ≤ R₀ := hR₀ hy
      rw [Metric.mem_ball]
      linarith [le_max_left R₀ 1]
  have hF := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ_reg R
  let F : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF.toFinset
  have hcell_a_eq : Metric.laguerreCell φ a.1 = ⋂ q ∈ F, Metric.laguerreHalfSpace a.1 q :=
    laguerreCell_eq_biInter_laguerreHalfSpace_finset hφ_reg (hφ_ne a.1 a.2) hR_ball
  have hbF : b.1 ∈ F := hF.mem_toFinset.mpr
    ⟨b.2, y₁, Metric.ball_subset_closedBall (hR_ball hy₁a), hy₁b⟩
  have hcF : c.1 ∈ F := hF.mem_toFinset.mpr
    ⟨c.2, y₂, Metric.ball_subset_closedBall (hR_ball hy₂a), hy₂c⟩
  have hFa_ne : (F.erase a.1).Nonempty :=
    ⟨b.1, Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hab.1.symm, hbF⟩⟩
  obtain ⟨u_a, hu_a⟩ :=
    nonempty_openLaguerreCell_of_isRegular_isGeneralPosition hφ_reg hφ_gp hφ_ne a.2
  have ha_open : IsOpen (Metric.openLaguerreCell φ a.1) :=
    isOpen_openLaguerreCell_of_isRegularSiteSet hφ_reg a.1
  obtain ⟨ε_a, hε_a, hball_a⟩ := Metric.isOpen_iff.mp ha_open u_a hu_a
  let triples : Finset (Finset (EuclideanSpace ℝ (Fin d) × ℝ)) := F.powersetCard 3
  let quads : Finset (Finset (EuclideanSpace ℝ (Fin d) × ℝ)) := F.powersetCard 4
  have htriples_ne_top : ∀ T ∈ triples, multiSiteSubspace T ≠ ⊤ := by
    intro T hT
    rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT3⟩
    have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
    have hfin := finrank_multiSiteSubspace_le hφ_gp hφ_inj hT_sub (k := 2) (by decide) hd
      (by omega)
    intro htop
    rw [htop, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hfin
    omega
  obtain ⟨u₀, hu₀_ball, hu₀_avoid⟩ := exists_mem_ball_avoid u_a hε_a
    (triples.image multiSiteSubspace) (by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨T, hT, rfl⟩
      exact htriples_ne_top T hT)
  have hu₀_open : u₀ ∈ Metric.openLaguerreCell φ a.1 := hball_a hu₀_ball
  let H₁ := multiSiteSubspace ({a.1, b.1} : Finset _)
  have hy₁H₁ : y₁ ∈ H₁ := by
    rw [mem_multiSiteSubspace_iff]
    intro q₁ hq₁ q₂ hq₂
    have heq : Metric.laguerreWeightPower y₁ a.1 = Metric.laguerreWeightPower y₁ b.1 :=
      le_antisymm (hy₁a b.1 b.2) (hy₁b a.1 a.2)
    rcases Finset.mem_insert.mp hq₁ with rfl | hq₁ <;>
      rcases Finset.mem_insert.mp hq₂ with rfl | hq₂
    · rfl
    · rw [Finset.mem_singleton] at hq₂; subst hq₂; exact heq
    · rw [Finset.mem_singleton] at hq₁; subst hq₁; exact heq.symm
    · rw [Finset.mem_singleton] at hq₁ hq₂; subst hq₁ hq₂; rfl
  have hH₁_fin : Module.finrank ℝ H₁.direction = d - 1 :=
    finrank_multiSiteSubspace_pair
      (fun h ↦ hab.1 (Subtype.ext (hφ_inj a.2 b.2 h))) hy₁H₁
  let bad1_3 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    ((F.erase a.1).erase b.1).image (fun q ↦ multiSiteSubspace ({a.1, b.1, q} : Finset _))
  let bad1_4 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    quads.image (fun T ↦ affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)))
  have hbad1_avoid : ∀ S ∈ bad1_3 ∪ bad1_4,
      ¬ ((H₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set _)) := by
    intro S hS hsub
    rcases Finset.mem_union.mp hS with hS3 | hS4
    · rcases Finset.mem_image.mp hS3 with ⟨q, hq, rfl⟩
      simp only [Finset.mem_erase] at hq
      obtain ⟨y₀, hy₀a, hy₀b, hy₀_strict⟩ := hab.2
      have hy₀H₁ : y₀ ∈ H₁ := by
        rw [mem_multiSiteSubspace_iff]
        intro r₁ hr₁ r₂ hr₂
        have heq : Metric.laguerreWeightPower y₀ a.1 = Metric.laguerreWeightPower y₀ b.1 :=
          le_antisymm (hy₀a b.1 b.2) (hy₀b a.1 a.2)
        rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
          rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
        · rfl
        · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq
        · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm
        · rw [Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂; rfl
      have hy₀_mem := hsub hy₀H₁
      rw [SetLike.mem_coe, mem_multiSiteSubspace_iff] at hy₀_mem
      have hlt := hy₀_strict q (hF.mem_toFinset.mp hq.2.2).1 hq.2.1 hq.1
      have heq := hy₀_mem a.1 (by simp) q (by simp)
      linarith
    · rcases Finset.mem_image.mp hS4 with ⟨T, hT, rfl⟩
      rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT4⟩
      have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
      have hW_fin : Module.finrank ℝ
          (affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _))).direction < d - 1 := by
        rcases eq_or_lt_of_le hd with rfl | hd3
        · have hbot : multiSiteSubspace T = ⊥ := by
            refine SetLike.coe_injective ?_
            rw [AffineSubspace.bot_coe, Set.eq_empty_iff_forall_notMem]
            intro y hy
            have hle := (isGeneralPositionSiteSet_iff.mp hφ_gp).2 y
              (Metric.laguerreWeightPower y
                (Classical.choose (Finset.card_pos.mp (by omega : 0 < T.card)))) T hT_sub
              (fun p hp ↦ (mem_multiSiteSubspace_iff.mp hy) p hp _
                (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < T.card))))
            omega
          rw [hbot, AffineSubspace.bot_coe, insert_empty_eq]
          simp
        · have hfinT := finrank_multiSiteSubspace_le hφ_gp hφ_inj hT_sub (k := 3)
            (by decide) hd3 (by omega)
          have hfinW := finrank_affineSpan_insert_le u₀ (multiSiteSubspace T)
          omega
      have hdir_le := AffineSubspace.direction_le (show H₁ ≤ _ from hsub)
      have hmono := Submodule.finrank_mono hdir_le
      omega
  obtain ⟨y₁', ⟨hy₁'_ball, hy₁'H₁⟩, hy₁'_avoid⟩ :=
    exists_mem_ball_inter_affineSubspace_avoid H₁ hy₁H₁ hδ₁ (bad1_3 ∪ bad1_4) hbad1_avoid
  let H₂ := multiSiteSubspace ({a.1, c.1} : Finset _)
  have hy₂H₂ : y₂ ∈ H₂ := by
    rw [mem_multiSiteSubspace_iff]
    intro q₁ hq₁ q₂ hq₂
    have heq : Metric.laguerreWeightPower y₂ a.1 = Metric.laguerreWeightPower y₂ c.1 :=
      le_antisymm (hy₂a c.1 c.2) (hy₂c a.1 a.2)
    rcases Finset.mem_insert.mp hq₁ with rfl | hq₁ <;>
      rcases Finset.mem_insert.mp hq₂ with rfl | hq₂
    · rfl
    · rw [Finset.mem_singleton] at hq₂; subst hq₂; exact heq
    · rw [Finset.mem_singleton] at hq₁; subst hq₁; exact heq.symm
    · rw [Finset.mem_singleton] at hq₁ hq₂; subst hq₁ hq₂; rfl
  have hH₂_fin : Module.finrank ℝ H₂.direction = d - 1 :=
    finrank_multiSiteSubspace_pair
      (fun h ↦ hac.1 (Subtype.ext (hφ_inj a.2 c.2 h))) hy₂H₂
  have hu₀_not_H₂ : u₀ ∉ H₂ := by
    intro hu₀H₂
    have heq := (mem_multiSiteSubspace_iff.mp hu₀H₂) a.1 (by simp) c.1 (by simp)
    have hlt := hu₀_open c.1 c.2 (Subtype.coe_ne_coe.mpr hac.1.symm)
    linarith
  let bad2_3 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    ((F.erase a.1).erase c.1).image (fun q ↦ multiSiteSubspace ({a.1, c.1, q} : Finset _))
  let bad2_line : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    {affineSpan ℝ ({u₀, y₁'} : Set (EuclideanSpace ℝ (Fin d)))}
  let bad2_T3 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    triples.image (fun T ↦ affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)))
  let bad2_T4 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :=
    quads.image (fun T ↦ affineSpan ℝ (insert u₀ (insert y₁' (multiSiteSubspace T : Set _))))
  have hbad2_avoid : ∀ S ∈ bad2_3 ∪ (bad2_line ∪ (bad2_T3 ∪ bad2_T4)),
      ¬ ((H₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ (S : Set _)) := by
    intro S hS
    rcases Finset.mem_union.mp hS with hS3 | hS'
    · rcases Finset.mem_image.mp hS3 with ⟨q, hq, rfl⟩
      simp only [Finset.mem_erase] at hq
      obtain ⟨y₀, hy₀a, hy₀c, hy₀_strict⟩ := hac.2
      have hy₀H₂ : y₀ ∈ H₂ := by
        rw [mem_multiSiteSubspace_iff]
        intro r₁ hr₁ r₂ hr₂
        have heq : Metric.laguerreWeightPower y₀ a.1 = Metric.laguerreWeightPower y₀ c.1 :=
          le_antisymm (hy₀a c.1 c.2) (hy₀c a.1 a.2)
        rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
          rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
        · rfl
        · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq
        · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm
        · rw [Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂; rfl
      intro hsub
      have hy₀_mem := hsub hy₀H₂
      rw [SetLike.mem_coe, mem_multiSiteSubspace_iff] at hy₀_mem
      have hlt := hy₀_strict q (hF.mem_toFinset.mp hq.2.2).1 hq.2.1 hq.1
      have heq := hy₀_mem a.1 (by simp) q (by simp)
      linarith
    · rcases Finset.mem_union.mp hS' with hSl | hS''
      · rw [Finset.mem_singleton] at hSl
        subst hSl
        refine affineSubspace_not_subset_of_finrank_le hy₂H₂
          (mem_affineSpan ℝ (Set.mem_insert _ _)) hu₀_not_H₂ hH₂_fin ?_
        rw [direction_affineSpan, vectorSpan_pair]
        exact (finrank_span_le_card _).trans (by simp; omega)
      · rcases Finset.mem_union.mp hS'' with hST3 | hST4
        · rcases Finset.mem_image.mp hST3 with ⟨T, hT, rfl⟩
          rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT3⟩
          have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
          have hfinT := finrank_multiSiteSubspace_le hφ_gp hφ_inj hT_sub (k := 2) (by decide) hd
            (by omega)
          have hfinW := finrank_affineSpan_insert_le u₀ (multiSiteSubspace T)
          exact affineSubspace_not_subset_of_finrank_le hy₂H₂
            (mem_affineSpan ℝ (Set.mem_insert _ _)) hu₀_not_H₂ hH₂_fin (by omega)
        · rcases Finset.mem_image.mp hST4 with ⟨T, hT, rfl⟩
          rcases Finset.mem_powersetCard.mp hT with ⟨hTF, hT4⟩
          have hT_sub : ↑T ⊆ φ := fun q hq ↦ (hF.mem_toFinset.mp (hTF hq)).1
          refine affineSubspace_not_subset_of_finrank_le hy₂H₂
            (mem_affineSpan ℝ (Set.mem_insert _ _)) hu₀_not_H₂ hH₂_fin ?_
          rcases eq_or_lt_of_le hd with rfl | hd3
          · have hbot : multiSiteSubspace T = ⊥ := by
              refine SetLike.coe_injective ?_
              rw [AffineSubspace.bot_coe, Set.eq_empty_iff_forall_notMem]
              intro y hy
              have hle := (isGeneralPositionSiteSet_iff.mp hφ_gp).2 y
                (Metric.laguerreWeightPower y
                  (Classical.choose (Finset.card_pos.mp (by omega : 0 < T.card)))) T hT_sub
                (fun p hp ↦ (mem_multiSiteSubspace_iff.mp hy) p hp _
                  (Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < T.card))))
              omega
            rw [hbot, AffineSubspace.bot_coe, insert_empty_eq, direction_affineSpan,
              vectorSpan_pair]
            exact (finrank_span_le_card _).trans (by simp)
          · have hfinT := finrank_multiSiteSubspace_le hφ_gp hφ_inj hT_sub (k := 3)
              (by decide) hd3 (by omega)
            have hfinW := finrank_affineSpan_insert_two_le u₀ y₁' (multiSiteSubspace T)
            omega
  obtain ⟨y₂', ⟨hy₂'_ball, hy₂'H₂⟩, hy₂'_avoid⟩ :=
    exists_mem_ball_inter_affineSubspace_avoid H₂ hy₂H₂ hδ₂
      (bad2_3 ∪ (bad2_line ∪ (bad2_T3 ∪ bad2_T4))) hbad2_avoid
  have hy₁'_ca : y₁' ∈ Metric.laguerreCell φ a.1 :=
    (h₁ba y₁' hy₁'_ball).mpr
      (Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        ((mem_multiSiteSubspace_iff.mp hy₁'H₁) a.1 (by simp) b.1 (by simp)).le)
  have hy₁'_cb : y₁' ∈ Metric.laguerreCell φ b.1 :=
    (h₁bb y₁' hy₁'_ball).mpr
      (Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        ((mem_multiSiteSubspace_iff.mp hy₁'H₁) b.1 (by simp) a.1 (by simp)).le)
  have hy₁'_strict : ∀ q ∈ (F.erase a.1).erase b.1,
      Metric.laguerreWeightPower y₁' a.1 < Metric.laguerreWeightPower y₁' q := by
    intro q hq
    have hqφ : q ∈ φ :=
      (hF.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
    refine lt_of_le_of_ne (hy₁'_ca q hqφ) fun heq ↦ ?_
    apply hy₁'_avoid (multiSiteSubspace ({a.1, b.1, q} : Finset _))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
    rw [mem_multiSiteSubspace_iff]
    have heq_ab := (mem_multiSiteSubspace_iff.mp hy₁'H₁) a.1 (by simp) b.1 (by simp)
    intro r₁ hr₁ r₂ hr₂
    rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
      rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
    · rfl
    · rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
      · exact heq_ab
      · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq
    · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
      · exact heq_ab.symm
      · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm
    · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
      · rfl
      · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq_ab.symm.trans heq
      · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm.trans heq_ab
      · rw [Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂; rfl
  have hy₂'_ca : y₂' ∈ Metric.laguerreCell φ a.1 :=
    (h₂ba y₂' hy₂'_ball).mpr
      (Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        ((mem_multiSiteSubspace_iff.mp hy₂'H₂) a.1 (by simp) c.1 (by simp)).le)
  have hy₂'_cc : y₂' ∈ Metric.laguerreCell φ c.1 :=
    (h₂bb y₂' hy₂'_ball).mpr
      (Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
        ((mem_multiSiteSubspace_iff.mp hy₂'H₂) c.1 (by simp) a.1 (by simp)).le)
  have hy₂'_strict : ∀ q ∈ (F.erase a.1).erase c.1,
      Metric.laguerreWeightPower y₂' a.1 < Metric.laguerreWeightPower y₂' q := by
    intro q hq
    have hqφ : q ∈ φ :=
      (hF.mem_toFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq))).1
    refine lt_of_le_of_ne (hy₂'_ca q hqφ) fun heq ↦ ?_
    apply hy₂'_avoid (multiSiteSubspace ({a.1, c.1, q} : Finset _))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
    rw [mem_multiSiteSubspace_iff]
    have heq_ac := (mem_multiSiteSubspace_iff.mp hy₂'H₂) a.1 (by simp) c.1 (by simp)
    intro r₁ hr₁ r₂ hr₂
    rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
      rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
    · rfl
    · rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
      · exact heq_ac
      · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq
    · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
      · exact heq_ac.symm
      · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm
    · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁ <;>
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
      · rfl
      · rw [Finset.mem_singleton] at hr₂; subst hr₂; exact heq_ac.symm.trans heq
      · rw [Finset.mem_singleton] at hr₁; subst hr₁; exact heq.symm.trans heq_ac
      · rw [Finset.mem_singleton] at hr₁ hr₂; subst hr₁ hr₂; rfl
  have hy₂'_not_line : y₂' ∉ affineSpan ℝ ({u₀, y₁'} : Set (EuclideanSpace ℝ (Fin d))) :=
    hy₂'_avoid _
      (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  let dir : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (1 - t) • (y₁' - u₀) + t • (y₂' - u₀)
  let gap : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ := fun q ↦
    Metric.laguerreWeightPower u₀ q - Metric.laguerreWeightPower u₀ a.1
  have hgap_pos : ∀ q ∈ F.erase a.1, 0 < gap q := by
    intro q hq
    have hqφ : q ∈ φ := (hF.mem_toFinset.mp (Finset.mem_of_mem_erase hq)).1
    exact sub_pos.mpr (hu₀_open q hqφ (Finset.ne_of_mem_erase hq))
  let rate : (EuclideanSpace ℝ (Fin d) × ℝ) → ℝ → ℝ := fun q t ↦
    max (2 * ⟪dir t, q.1 - a.1.1⟫ / gap q) 0
  let M : ℝ → ℝ := fun t ↦ (F.erase a.1).sup' hFa_ne (fun q ↦ rate q t)
  have hray_diff : ∀ (v : EuclideanSpace ℝ (Fin d)) (r : ℝ) (q : EuclideanSpace ℝ (Fin d) × ℝ),
      Metric.laguerreWeightPower (u₀ + r • v) q - Metric.laguerreWeightPower (u₀ + r • v) a.1 =
        gap q - 2 * r * ⟪v, q.1 - a.1.1⟫ := by
    intro v r q
    simp only [gap, Metric.laguerreWeightPower_apply]
    rw [show u₀ + r • v - q.1 = (u₀ - q.1) + r • v by abel,
      show u₀ + r • v - a.1.1 = (u₀ - a.1.1) + r • v by abel,
      norm_add_sq_real, norm_add_sq_real]
    have hin : ⟪u₀ - q.1, r • v⟫ - ⟪u₀ - a.1.1, r • v⟫ = -r * ⟪v, q.1 - a.1.1⟫ := by
      rw [real_inner_smul_right, real_inner_smul_right, ← mul_sub, ← inner_sub_left,
        real_inner_comm]
      have hsub : (u₀ - q.1) - (u₀ - a.1.1) = -(q.1 - a.1.1) := by abel
      rw [hsub, inner_neg_right]; ring
    linarith
  have hdir_ne : ∀ t : ℝ, dir t ≠ 0 := by
    intro t h0
    by_cases ht0 : t = 0
    · dsimp [dir] at h0
      rw [ht0, sub_zero, one_smul, zero_smul, add_zero] at h0
      have hyu : y₁' = u₀ := sub_eq_zero.mp h0
      have hlt := hu₀_open b.1 b.2 (Subtype.coe_ne_coe.mpr hab.1.symm)
      have hle : Metric.laguerreWeightPower u₀ b.1 = Metric.laguerreWeightPower u₀ a.1 :=
        hyu ▸ le_antisymm (hy₁'_cb a.1 a.2) (hy₁'_ca b.1 b.2)
      linarith
    · apply hy₂'_not_line
      have hmul : t • (y₂' - u₀) = -((1 - t) • (y₁' - u₀)) := eq_neg_of_add_eq_zero_right h0
      have hy₂_eq : y₂' = (-( (1 - t) / t )) • (y₁' -ᵥ u₀) +ᵥ u₀ := by
        calc y₂' = t⁻¹ • (t • (y₂' - u₀)) + u₀ := by
              rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]; abel
          _ = t⁻¹ • (-((1 - t) • (y₁' - u₀))) + u₀ := by rw [hmul]
          _ = (-( (1 - t) / t )) • (y₁' -ᵥ u₀) +ᵥ u₀ := by
              rw [smul_neg, smul_smul, vsub_eq_sub, vadd_eq_add, ← neg_smul,
                div_eq_inv_mul]
      rw [hy₂_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (mem_affineSpan ℝ (Set.mem_insert _ _))))
        (mem_affineSpan ℝ (Set.mem_insert _ _))
  have hM_pos : ∀ t : ℝ, 0 < M t := by
    intro t
    by_contra! hle
    have hall_le : ∀ q ∈ F.erase a.1, 2 * ⟪dir t, q.1 - a.1.1⟫ ≤ 0 := by
      intro q hq
      have hr_le : rate q t ≤ 0 := (Finset.le_sup' (fun q ↦ rate q t) hq).trans hle
      have hdiv_le : 2 * ⟪dir t, q.1 - a.1.1⟫ / gap q ≤ 0 := (le_max_left _ _).trans hr_le
      simpa using (div_le_iff₀ (hgap_pos q hq)).mp hdiv_le
    let rbig : ℝ := (R + ‖u₀‖ + 1) / ‖dir t‖
    have hR_nn : 0 ≤ R := by dsimp [R]; linarith [le_max_right R₀ 1]
    have hrbig_nn : 0 ≤ rbig :=
      div_nonneg (by positivity) (norm_nonneg _)
    have hbig_cell : u₀ + rbig • dir t ∈ Metric.laguerreCell φ a.1 := by
      rw [hcell_a_eq, mem_iInter₂]
      intro q hqF
      rw [← Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace]
      by_cases hqa : q = a.1
      · subst hqa; rfl
      · have hqer : q ∈ F.erase a.1 := Finset.mem_erase.mpr ⟨hqa, hqF⟩
        rw [← sub_nonneg, hray_diff (dir t) rbig q]
        have hmul_le : 2 * rbig * ⟪dir t, q.1 - a.1.1⟫ ≤ 0 := by
          have := hall_le q hqer
          nlinarith
        linarith [hgap_pos q hqer]
    have hball := hR_ball hbig_cell
    rw [Metric.mem_ball, dist_zero_right] at hball
    have hnorm_ge : R + 1 ≤ ‖u₀ + rbig • dir t‖ := by
      have h1 : ‖rbig • dir t‖ = R + ‖u₀‖ + 1 := by
        rw [norm_smul, Real.norm_of_nonneg hrbig_nn]
        dsimp [rbig]
        rw [div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (hdir_ne t))]
      have htri : ‖rbig • dir t‖ ≤ ‖u₀ + rbig • dir t‖ + ‖u₀‖ := by
        calc ‖rbig • dir t‖ = ‖(u₀ + rbig • dir t) - u₀‖ := by abel_nf
          _ ≤ ‖u₀ + rbig • dir t‖ + ‖u₀‖ := norm_sub_le _ _
      linarith
    linarith
  let r : ℝ → ℝ := fun t ↦ (M t)⁻¹
  let z : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ u₀ + r t • dir t
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t ↦ inv_pos.mpr (hM_pos t)
  have hz_cell : ∀ t : ℝ, z t ∈ Metric.laguerreCell φ a.1 := by
    intro t
    rw [hcell_a_eq, mem_iInter₂]
    intro q hqF
    rw [← Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace]
    by_cases hqa : q = a.1
    · subst hqa; rfl
    · have hqer : q ∈ F.erase a.1 := Finset.mem_erase.mpr ⟨hqa, hqF⟩
      have hgap := hgap_pos q hqer
      have hrate : 2 * ⟪dir t, q.1 - a.1.1⟫ / gap q ≤ M t :=
        (le_max_left _ _).trans (Finset.le_sup' (fun q ↦ rate q t) hqer)
      have hmul : 2 * ⟪dir t, q.1 - a.1.1⟫ ≤ M t * gap q := (div_le_iff₀ hgap).mp hrate
      have hmul' : 2 * r t * ⟪dir t, q.1 - a.1.1⟫ ≤ gap q := by
        calc 2 * r t * ⟪dir t, q.1 - a.1.1⟫ = (M t)⁻¹ * (2 * ⟪dir t, q.1 - a.1.1⟫) := by ring
          _ ≤ (M t)⁻¹ * (M t * gap q) := mul_le_mul_of_nonneg_left hmul (hr_pos t).le
          _ = gap q := by rw [← mul_assoc, inv_mul_cancel₀ (hM_pos t).ne', one_mul]
      rw [← sub_nonneg, hray_diff (dir t) (r t) q]
      linarith
  have hz_cont : Continuous z := by
    have hdir_c : Continuous dir := by dsimp [dir]; fun_prop
    have hM_c : Continuous M := continuous_finset_sup'_real (F.erase a.1) hFa_ne _ fun q _ ↦
      (((hdir_c.inner continuous_const).const_mul 2).div_const _).max continuous_const
    have hr_c : Continuous r := hM_c.inv₀ (fun t ↦ (hM_pos t).ne')
    exact continuous_const.add (hr_c.smul hdir_c)
  let K : ℝ → Finset (EuclideanSpace ℝ (Fin d) × ℝ) := fun t ↦
    (F.erase a.1).filter fun q ↦ z t ∈ Metric.laguerreCell φ q
  have hK_iff : ∀ t : ℝ, ∀ q ∈ F.erase a.1,
      q ∈ K t ↔ rate q t = M t := by
    intro t q hq
    have hqφ : q ∈ φ := (hF.mem_toFinset.mp (Finset.mem_of_mem_erase hq)).1
    have hgap := hgap_pos q hq
    have hrate_le : rate q t ≤ M t := Finset.le_sup' (fun q ↦ rate q t) hq
    rw [Finset.mem_filter]
    refine ⟨fun ⟨_, hcell⟩ ↦ ?_, fun heq ↦ ⟨hq, fun s hs ↦ ?_⟩⟩
    · have heq_pow : Metric.laguerreWeightPower (z t) q - Metric.laguerreWeightPower (z t) a.1 =
          0 := sub_eq_zero.mpr (le_antisymm (hcell a.1 a.2) (hz_cell t q hqφ))
      rw [hray_diff (dir t) (r t) q] at heq_pow
      have hdiv : 2 * ⟪dir t, q.1 - a.1.1⟫ / gap q = M t := by
        have hr_ne : r t ≠ 0 := (hr_pos t).ne'
        have hga : 2 * r t * ⟪dir t, q.1 - a.1.1⟫ = gap q := by linarith
        have h2 : 2 * ⟪dir t, q.1 - a.1.1⟫ = gap q * M t := by
          calc 2 * ⟪dir t, q.1 - a.1.1⟫ = (2 * r t * ⟪dir t, q.1 - a.1.1⟫) * M t := by
                dsimp [r]; field_simp [(hM_pos t).ne']
            _ = gap q * M t := by rw [hga]
        rw [h2, mul_div_cancel_left₀ _ hgap.ne']
      dsimp only [rate]
      rw [hdiv, max_eq_left (hM_pos t).le]
    · have hrate_pos : 0 < rate q t := heq.symm ▸ hM_pos t
      have hmax : rate q t = 2 * ⟪dir t, q.1 - a.1.1⟫ / gap q := by
        dsimp [rate] at hrate_pos ⊢
        rcases le_total (2 * ⟪dir t, q.1 - a.1.1⟫ / gap q) 0 with hle | hge
        · rw [max_eq_right hle] at hrate_pos
          exact absurd hrate_pos (lt_irrefl 0)
        · exact max_eq_left hge
      have hdiv_eq : 2 * ⟪dir t, q.1 - a.1.1⟫ / gap q = M t := hmax.symm.trans heq
      have heq_pow :
          Metric.laguerreWeightPower (z t) q = Metric.laguerreWeightPower (z t) a.1 := by
        rw [← sub_eq_zero, hray_diff (dir t) (r t) q]
        have : 2 * r t * ⟪dir t, q.1 - a.1.1⟫ = gap q := by
          dsimp [r]
          calc 2 * (M t)⁻¹ * ⟪dir t, q.1 - a.1.1⟫ = (2 * ⟪dir t, q.1 - a.1.1⟫ / gap q) *
              (M t)⁻¹ * gap q := by field_simp [hgap.ne']
            _ = M t * (M t)⁻¹ * gap q := by rw [hdiv_eq]
            _ = gap q := by rw [mul_inv_cancel₀ (hM_pos t).ne', one_mul]
        linarith
      exact heq_pow.le.trans (hz_cell t s hs)
  have hK_ne : ∀ t : ℝ, (K t).Nonempty := by
    intro t
    obtain ⟨q, hq, hq_eq⟩ := Finset.exists_mem_eq_sup' hFa_ne (fun q ↦ rate q t)
    exact ⟨q, (hK_iff t q hq).mpr hq_eq.symm⟩
  have hK_card : ∀ t : ℝ, (K t).card ≤ 2 := by
    intro t
    by_contra! hgt2
    obtain ⟨s, hs_sub, hs_3⟩ := Finset.exists_subset_card_eq (show 3 ≤ (K t).card by omega)
    obtain ⟨q₁, q₂, q₃, h12, h13, h23, hs_eq⟩ := Finset.card_eq_three.mp hs_3
    have hm1 := Finset.mem_filter.mp (hs_sub (hs_eq ▸ Finset.mem_insert_self q₁ _))
    have hm2 := Finset.mem_filter.mp
      (hs_sub (hs_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self q₂ _)))
    have hm3 := Finset.mem_filter.mp (hs_sub (hs_eq ▸ Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self q₃))))
    let T : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := {a.1, q₁, q₂, q₃}
    have hTF : T ⊆ F := by
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact hF.mem_toFinset.mpr ⟨a.2, u₀, Metric.ball_subset_closedBall (hR_ball
          (Metric.openLaguerreCell_subset_laguerreCell φ a.1 hu₀_open)),
          Metric.openLaguerreCell_subset_laguerreCell φ a.1 hu₀_open⟩
      · rcases Finset.mem_insert.mp hq with rfl | hq
        · exact Finset.mem_of_mem_erase hm1.1
        · rcases Finset.mem_insert.mp hq with rfl | hq
          · exact Finset.mem_of_mem_erase hm2.1
          · rw [Finset.mem_singleton] at hq; exact hq ▸ Finset.mem_of_mem_erase hm3.1
    have hT4 : T.card = 4 := Finset.card_eq_four.mpr ⟨a.1, q₁, q₂, q₃,
      (Finset.ne_of_mem_erase hm1.1).symm, (Finset.ne_of_mem_erase hm2.1).symm,
      (Finset.ne_of_mem_erase hm3.1).symm, h12, h13, h23, rfl⟩
    have hT_mem : T ∈ quads := Finset.mem_powersetCard.mpr ⟨hTF, hT4⟩
    have hz_T : z t ∈ multiSiteSubspace T := by
      rw [mem_multiSiteSubspace_iff]
      intro r₁ hr₁ r₂ hr₂
      have hr₁_cell : z t ∈ Metric.laguerreCell φ r₁ := by
        rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
        · exact hz_cell t
        · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
          · exact hm1.2
          · rcases Finset.mem_insert.mp hr₁ with rfl | hr₁
            · exact hm2.2
            · rw [Finset.mem_singleton] at hr₁; exact hr₁ ▸ hm3.2
      have hr₂_cell : z t ∈ Metric.laguerreCell φ r₂ := by
        rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
        · exact hz_cell t
        · rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
          · exact hm1.2
          · rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
            · exact hm2.2
            · rw [Finset.mem_singleton] at hr₂; exact hr₂ ▸ hm3.2
      exact le_antisymm (hr₁_cell r₂ (hF.mem_toFinset.mp (hTF hr₂)).1)
        (hr₂_cell r₁ (hF.mem_toFinset.mp (hTF hr₁)).1)
    by_cases ht0 : t = 0
    · apply hy₁'_avoid (affineSpan ℝ (insert u₀ (multiSiteSubspace T : Set _)))
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT_mem))
      have hz0 : z t = u₀ + r 0 • (y₁' - u₀) := by
        simp [z, dir, ht0]
      have hy₁_eq : y₁' = (r 0)⁻¹ • (z t -ᵥ u₀) +ᵥ u₀ := by
        rw [hz0, vsub_eq_sub, vadd_eq_add, show u₀ + r 0 • (y₁' - u₀) - u₀ = r 0 • (y₁' - u₀) by
          abel, smul_smul, inv_mul_cancel₀ (hr_pos 0).ne', one_smul]
        abel
      rw [hy₁_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
          (mem_affineSpan ℝ (Set.mem_insert_of_mem _ hz_T))
          (mem_affineSpan ℝ (Set.mem_insert _ _))))
        (mem_affineSpan ℝ (Set.mem_insert _ _))
    · apply hy₂'_avoid (affineSpan ℝ (insert u₀ (insert y₁' (multiSiteSubspace T : Set _))))
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ hT_mem))))
      have hy₂_eq : y₂' = ((t * r t)⁻¹ • (z t -ᵥ u₀) -
          ((1 - t) / t) • (y₁' -ᵥ u₀)) +ᵥ u₀ := by
        have h1 : z t - u₀ = (r t * (1 - t)) • (y₁' - u₀) + (t * r t) • (y₂' - u₀) := by
          dsimp [z, dir]; module
        have h2 : (t * r t) • (y₂' - u₀) = (z t - u₀) - (r t * (1 - t)) • (y₁' - u₀) :=
          eq_sub_of_add_eq' h1.symm
        have htr : t * r t ≠ 0 := mul_ne_zero ht0 (hr_pos t).ne'
        calc y₂' = (t * r t)⁻¹ • ((t * r t) • (y₂' - u₀)) + u₀ := by
                rw [smul_smul, inv_mul_cancel₀ htr, one_smul]; abel
          _ = (t * r t)⁻¹ • ((z t - u₀) - (r t * (1 - t)) • (y₁' - u₀)) + u₀ := by rw [h2]
          _ = ((t * r t)⁻¹ • (z t -ᵥ u₀) - ((1 - t) / t) • (y₁' -ᵥ u₀)) +ᵥ u₀ := by
                rw [smul_sub, smul_smul, vsub_eq_sub, vsub_eq_sub, vadd_eq_add]
                have hcoeff : (t * r t)⁻¹ * (r t * (1 - t)) = (1 - t) / t := by
                  field_simp [ht0, (hr_pos t).ne']
                rw [hcoeff]
      rw [hy₂_eq]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (Submodule.sub_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
            (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz_T)))
            (mem_affineSpan ℝ (Set.mem_insert _ _))))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction
            (mem_affineSpan ℝ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
            (mem_affineSpan ℝ (Set.mem_insert _ _)))))
        (mem_affineSpan ℝ (Set.mem_insert _ _))
  have hK0 : K 0 = {b.1} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hqer : q ∈ F.erase a.1 := (Finset.mem_filter.mp hq).1
      have hr_eq : rate q 0 = M 0 := (hK_iff 0 q hqer).mp hq
      have hb_rate : rate b.1 0 = 1 := by
        have heq_ab :
            Metric.laguerreWeightPower y₁' b.1 - Metric.laguerreWeightPower y₁' a.1 = 0 :=
          sub_eq_zero.mpr (le_antisymm (hy₁'_cb a.1 a.2) (hy₁'_ca b.1 b.2))
        have hray1 := hray_diff (y₁' - u₀) 1 b.1
        rw [show u₀ + (1 : ℝ) • (y₁' - u₀) = y₁' by module, mul_one] at hray1
        have h2 : 2 * ⟪dir 0, b.1.1 - a.1.1⟫ = gap b.1 := by
          dsimp [dir]; simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith
        dsimp only [rate]
        rw [h2, div_self (hgap_pos b.1 (Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr hab.1.symm, hbF⟩)).ne', max_eq_left zero_le_one]
      have hM0_ge : 1 ≤ M 0 := by
        rw [← hb_rate]
        exact Finset.le_sup' (fun q ↦ rate q 0)
          (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hab.1.symm, hbF⟩)
      by_contra hqb
      have hq_mem : q ∈ (F.erase a.1).erase b.1 := Finset.mem_erase.mpr ⟨hqb, hqer⟩
      have hlt := hy₁'_strict q hq_mem
      have hray1 := hray_diff (y₁' - u₀) 1 q
      rw [show u₀ + (1 : ℝ) • (y₁' - u₀) = y₁' by module, mul_one] at hray1
      have hlt_inner : 2 * ⟪dir 0, q.1 - a.1.1⟫ < gap q := by
        dsimp [dir]; simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith
      have hrate_lt : rate q 0 < 1 :=
        max_lt ((div_lt_one (hgap_pos q hqer)).mpr hlt_inner) zero_lt_one
      linarith
    · rintro rfl
      have hqer : b.1 ∈ F.erase a.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hab.1.symm, hbF⟩
      rw [hK_iff 0 b.1 hqer]
      refine le_antisymm (Finset.le_sup' (fun q ↦ rate q 0) hqer) ?_
      refine Finset.sup'_le hFa_ne _ fun q hq ↦ ?_
      have hb_rate : rate b.1 0 = 1 := by
        have heq_ab :
            Metric.laguerreWeightPower y₁' b.1 - Metric.laguerreWeightPower y₁' a.1 = 0 :=
          sub_eq_zero.mpr (le_antisymm (hy₁'_cb a.1 a.2) (hy₁'_ca b.1 b.2))
        have hray1 := hray_diff (y₁' - u₀) 1 b.1
        rw [show u₀ + (1 : ℝ) • (y₁' - u₀) = y₁' by module, mul_one] at hray1
        have h2 : 2 * ⟪dir 0, b.1.1 - a.1.1⟫ = gap b.1 := by
          dsimp [dir]; simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith
        dsimp only [rate]
        rw [h2, div_self (hgap_pos b.1 hqer).ne', max_eq_left zero_le_one]
      rw [hb_rate]
      by_cases hqb : q = b.1
      · subst hqb; exact hb_rate.le
      · have hlt := hy₁'_strict q (Finset.mem_erase.mpr ⟨hqb, hq⟩)
        have hray1 := hray_diff (y₁' - u₀) 1 q
        rw [show u₀ + (1 : ℝ) • (y₁' - u₀) = y₁' by module, mul_one] at hray1
        have hlt_inner : 2 * ⟪dir 0, q.1 - a.1.1⟫ < gap q := by
          dsimp [dir]; simp only [sub_zero, one_smul, zero_smul, add_zero]; linarith
        exact (max_lt ((div_lt_one (hgap_pos q hq)).mpr hlt_inner) zero_lt_one).le
  have hK1 : K 1 = {c.1} := by
    ext q
    rw [Finset.mem_singleton]
    constructor
    · intro hq
      have hqer : q ∈ F.erase a.1 := (Finset.mem_filter.mp hq).1
      have hr_eq : rate q 1 = M 1 := (hK_iff 1 q hqer).mp hq
      have hc_rate : rate c.1 1 = 1 := by
        have heq_ac :
            Metric.laguerreWeightPower y₂' c.1 - Metric.laguerreWeightPower y₂' a.1 = 0 :=
          sub_eq_zero.mpr (le_antisymm (hy₂'_cc a.1 a.2) (hy₂'_ca c.1 c.2))
        have hray1 := hray_diff (y₂' - u₀) 1 c.1
        rw [show u₀ + (1 : ℝ) • (y₂' - u₀) = y₂' by module, mul_one] at hray1
        have h2 : 2 * ⟪dir 1, c.1.1 - a.1.1⟫ = gap c.1 := by
          dsimp [dir]; simp only [sub_self, zero_smul, one_smul, zero_add]; linarith
        dsimp only [rate]
        rw [h2, div_self (hgap_pos c.1 (Finset.mem_erase.mpr
          ⟨Subtype.coe_ne_coe.mpr hac.1.symm, hcF⟩)).ne', max_eq_left zero_le_one]
      have hM1_ge : 1 ≤ M 1 :=
        calc (1 : ℝ) = rate c.1 1 := hc_rate.symm
          _ ≤ M 1 := Finset.le_sup' (fun q ↦ rate q 1)
            (Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hac.1.symm, hcF⟩)
      by_contra hqc
      have hq_mem : q ∈ (F.erase a.1).erase c.1 := Finset.mem_erase.mpr ⟨hqc, hqer⟩
      have hlt := hy₂'_strict q hq_mem
      have hray1 := hray_diff (y₂' - u₀) 1 q
      rw [show u₀ + (1 : ℝ) • (y₂' - u₀) = y₂' by module, mul_one] at hray1
      have hlt_inner : 2 * ⟪dir 1, q.1 - a.1.1⟫ < gap q := by
        dsimp [dir]; simp only [sub_self, zero_smul, one_smul, zero_add]; linarith
      have hrate_lt : rate q 1 < 1 :=
        max_lt ((div_lt_one (hgap_pos q hqer)).mpr hlt_inner) zero_lt_one
      linarith
    · rintro rfl
      have hqer : c.1 ∈ F.erase a.1 :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hac.1.symm, hcF⟩
      rw [hK_iff 1 c.1 hqer]
      refine le_antisymm (Finset.le_sup' (fun q ↦ rate q 1) hqer) ?_
      refine Finset.sup'_le hFa_ne _ fun q hq ↦ ?_
      have hc_rate : rate c.1 1 = 1 := by
        have heq_ac :
            Metric.laguerreWeightPower y₂' c.1 - Metric.laguerreWeightPower y₂' a.1 = 0 :=
          sub_eq_zero.mpr (le_antisymm (hy₂'_cc a.1 a.2) (hy₂'_ca c.1 c.2))
        have hray1 := hray_diff (y₂' - u₀) 1 c.1
        rw [show u₀ + (1 : ℝ) • (y₂' - u₀) = y₂' by module, mul_one] at hray1
        have h2 : 2 * ⟪dir 1, c.1.1 - a.1.1⟫ = gap c.1 := by
          dsimp [dir]; simp only [sub_self, zero_smul, one_smul, zero_add]; linarith
        dsimp only [rate]
        rw [h2, div_self (hgap_pos c.1 hqer).ne', max_eq_left zero_le_one]
      rw [hc_rate]
      by_cases hqc : q = c.1
      · subst hqc; exact hc_rate.le
      · have hlt := hy₂'_strict q (Finset.mem_erase.mpr ⟨hqc, hq⟩)
        have hray1 := hray_diff (y₂' - u₀) 1 q
        rw [show u₀ + (1 : ℝ) • (y₂' - u₀) = y₂' by module, mul_one] at hray1
        have hlt_inner : 2 * ⟪dir 1, q.1 - a.1.1⟫ < gap q := by
          dsimp [dir]; simp only [sub_self, zero_smul, one_smul, zero_add]; linarith
        exact (max_lt ((div_lt_one (hgap_pos q hq)).mpr hlt_inner) zero_lt_one).le
  have hK_const : ∀ t₀ : ℝ, ∀ q₁ ∈ K t₀, ∀ q₂ ∈ K t₀,
      ∀ (hq₁ : q₁ ∈ φ) (hq₂ : q₂ ∈ φ),
        edgeScale f a ⟨q₁, hq₁⟩ = edgeScale f a ⟨q₂, hq₂⟩ := by
    intro t₀ q₁ hq₁ q₂ hq₂ hq₁φ hq₂φ
    by_cases h12 : q₁ = q₂
    · subst h12; rfl
    have hK_pair : K t₀ = {q₁, q₂} := by
      have hsub : ({q₁, q₂} : Finset _) ⊆ K t₀ := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hq₁
        · rw [Finset.mem_singleton] at hx; exact hx ▸ hq₂
      have hcard2 : ({q₁, q₂} : Finset _).card = 2 := Finset.card_pair h12
      have hle := hK_card t₀
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hy₀_strict : ∀ q ∈ φ, q ≠ a.1 → q ≠ q₁ → q ≠ q₂ →
        Metric.laguerreWeightPower (z t₀) a.1 < Metric.laguerreWeightPower (z t₀) q := by
      intro q hqφ hqa hqq₁ hqq₂
      refine lt_of_le_of_ne (hz_cell t₀ q hqφ) fun heq ↦ ?_
      have hq_cell : z t₀ ∈ Metric.laguerreCell φ q :=
        fun s hs ↦ heq.symm.le.trans (hz_cell t₀ s hs)
      have hqF : q ∈ F := hF.mem_toFinset.mpr
        ⟨hqφ, z t₀, Metric.ball_subset_closedBall (hR_ball (hz_cell t₀)), hq_cell⟩
      have hqK : q ∈ K t₀ := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqa, hqF⟩, hq_cell⟩
      rw [hK_pair, Finset.mem_insert, Finset.mem_singleton] at hqK
      rcases hqK with rfl | rfl <;> contradiction
    have hF₀ := finite_cells_meeting_closedBall_of_isRegularSiteSet hφ_reg (‖z t₀‖ + 1)
    let F₀ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hF₀.toFinset
    have hF₀_sub : ↑F₀ ⊆ φ := fun q hq ↦ (hF₀.mem_toFinset.mp hq).1
    have hball_sub : ∀ y ∈ Metric.ball (z t₀) 1,
        y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (‖z t₀‖ + 1) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖y - z t₀‖ < 1 := Metric.mem_ball.mp hy
      have h2 : ‖y‖ ≤ ‖y - z t₀‖ + ‖z t₀‖ := by simpa using norm_add_le (y - z t₀) (z t₀)
      linarith
    have hF₀_cover : ∀ y ∈ Metric.ball (z t₀) 1, ∃ q ∈ F₀, y ∈ Metric.laguerreCell φ q := by
      intro y hy
      obtain ⟨q, hqφ, hq_cell⟩ := exists_mem_laguerreCell_of_isRegularSiteSet hφ_reg y
      exact ⟨q, hF₀.mem_toFinset.mpr ⟨hqφ, y, hball_sub y hy, hq_cell⟩, hq_cell⟩
    have hF₀_mem : ∀ q ∈ φ, ∀ y ∈ Metric.ball (z t₀) 1, y ∈ Metric.laguerreCell φ q → q ∈ F₀ :=
      fun q hqφ y hy hq_cell ↦ hF₀.mem_toFinset.mpr ⟨hqφ, y, hball_sub y hy, hq_cell⟩
    let p₁ : φ := ⟨q₁, hq₁φ⟩
    let p₂ : φ := ⟨q₂, hq₂φ⟩
    have ha₁ : a ≠ p₁ := fun h ↦
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq₁).1) (congrArg Subtype.val h).symm
    have ha₂ : a ≠ p₂ := fun h ↦
      (Finset.ne_of_mem_erase (Finset.mem_filter.mp hq₂).1) (congrArg Subtype.val h).symm
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ h12 (congrArg Subtype.val h)
    have hcell₁ : z t₀ ∈ Metric.laguerreCell φ p₁.1 := (Finset.mem_filter.mp hq₁).2
    have hcell₂ : z t₀ ∈ Metric.laguerreCell φ p₂.1 := (Finset.mem_filter.mp hq₂).2
    have hadj_a1 : TwoSiteAdj φ a p₁ := by
      obtain ⟨y, _, hya, hy1, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp hφ_inj
        ha₁ ha₂ hp₁₂ one_pos (hz_cell t₀) hcell₁ hcell₂ hy₀_strict hF₀_sub one_pos
        hF₀_cover hF₀_mem
      exact (twoSiteAdj_def _ _ _).mpr ⟨ha₁, y, hya, hy1, hstrict⟩
    have hadj_a2 : TwoSiteAdj φ a p₂ := by
      obtain ⟨y, _, hya, hy2, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp hφ_inj
        ha₂ ha₁ hp₁₂.symm one_pos (hz_cell t₀) hcell₂ hcell₁
        (fun q hq hqa hq2 hq1 ↦ hy₀_strict q hq hqa hq1 hq2) hF₀_sub one_pos hF₀_cover hF₀_mem
      exact (twoSiteAdj_def _ _ _).mpr ⟨ha₂, y, hya, hy2, hstrict⟩
    have hadj_12 : TwoSiteAdj φ p₁ p₂ := by
      have heq_a1 : Metric.laguerreWeightPower (z t₀) p₁.1 =
          Metric.laguerreWeightPower (z t₀) a.1 :=
        le_antisymm (hcell₁ a.1 a.2) (hz_cell t₀ p₁.1 hq₁φ)
      obtain ⟨y, _, hy1, hy2, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp hφ_inj
        hp₁₂ ha₁.symm ha₂.symm one_pos hcell₁ hcell₂ (hz_cell t₀)
        (fun q hq hq1 hq2 hqa ↦ heq_a1 ▸ hy₀_strict q hq hqa hq1 hq2) hF₀_sub one_pos
        hF₀_cover hF₀_mem
      exact (twoSiteAdj_def _ _ _).mpr ⟨hp₁₂, y, hy1, hy2, hstrict⟩
    have hs1 := edgeScale_spec_of_twoSiteAdj hφ_reg hφ_ne hψ_ne f hf hadj_a1
    have hs2 := edgeScale_spec_of_twoSiteAdj hφ_reg hφ_ne hψ_ne f hf hadj_a2
    have hs3 := edgeScale_spec_of_twoSiteAdj hφ_reg hφ_ne hψ_ne f hf hadj_12
    exact edgeScale_eq_of_twoSiteAdj_triangle hd hφ_gp hφ_inj f ha₁ ha₂ hp₁₂
      hs1.2.1 hs2.2.1 hs3.2.1
  let U : Set (Set.Icc (0 : ℝ) 1) :=
    {t | ∀ q ∈ K t.1, ∀ hq : q ∈ φ, edgeScale f a ⟨q, hq⟩ = edgeScale f a b}
  have hloc : ∀ t₀ : Set.Icc (0 : ℝ) 1, ∃ N ∈ 𝓝 t₀, ∀ t ∈ N, t ∈ U ↔ t₀ ∈ U := by
    intro t₀
    let N : Set (Set.Icc (0 : ℝ) 1) :=
      ⋂ q ∈ (F.erase a.1) \ K t₀.1,
        {t | Metric.laguerreWeightPower (z t.1) a.1 < Metric.laguerreWeightPower (z t.1) q}
    have hcont_sub : Continuous (fun t : Set.Icc (0 : ℝ) 1 ↦ z t.1) :=
      hz_cont.comp continuous_subtype_val
    have hN_open : IsOpen N := by
      refine ((F.erase a.1) \ K t₀.1).finite_toSet.isOpen_biInter fun q _ ↦ ?_
      exact isOpen_lt
        (((hcont_sub.sub continuous_const).norm.pow 2).add continuous_const)
        (((hcont_sub.sub continuous_const).norm.pow 2).add continuous_const)
    have ht₀N : t₀ ∈ N := by
      simp only [N, mem_iInter, mem_ofPred_eq, Finset.mem_sdiff]
      intro q ⟨hqer, hqK⟩
      have hqφ : q ∈ φ := (hF.mem_toFinset.mp (Finset.mem_of_mem_erase hqer)).1
      refine lt_of_le_of_ne (hz_cell t₀.1 q hqφ) fun heq ↦ hqK ?_
      exact Finset.mem_filter.mpr ⟨hqer, fun s hs ↦ heq.symm.le.trans (hz_cell t₀.1 s hs)⟩
    refine ⟨N, hN_open.mem_nhds ht₀N, fun t htN ↦ ?_⟩
    have hsub : K t.1 ⊆ K t₀.1 := by
      intro q hq
      have hqer : q ∈ F.erase a.1 := (Finset.mem_filter.mp hq).1
      by_contra hqK
      have hlt := mem_iInter₂.mp htN q (Finset.mem_sdiff.mpr ⟨hqer, hqK⟩)
      have hcell := (Finset.mem_filter.mp hq).2
      exact (not_le.mpr hlt) (hcell a.1 a.2)
    obtain ⟨q_t, hq_t⟩ := hK_ne t.1
    have hq_t_0 : q_t ∈ K t₀.1 := hsub hq_t
    have hq_t_φ : q_t ∈ φ := (hF.mem_toFinset.mp (Finset.mem_of_mem_erase
      (Finset.mem_filter.mp hq_t).1)).1
    constructor
    · intro ht q₀ hq₀ hq₀φ
      calc edgeScale f a ⟨q₀, hq₀φ⟩ = edgeScale f a ⟨q_t, hq_t_φ⟩ :=
            hK_const t₀.1 q₀ hq₀ q_t hq_t_0 hq₀φ hq_t_φ
        _ = edgeScale f a b := ht q_t hq_t hq_t_φ
    · intro ht₀ q hq hqφ
      have hq₀ : q ∈ K t₀.1 := hsub hq
      exact ht₀ q hq₀ hqφ
  have hU_clopen : IsClopen U := by
    refine ⟨isOpen_compl_iff.mp ?_, ?_⟩
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨N, hN, hNx⟩ := hloc x
      exact Filter.mem_of_superset hN fun y hy hyU ↦ hx ((hNx y hy).mp hyU)
    · rw [isOpen_iff_mem_nhds]
      intro x hx
      obtain ⟨N, hN, hNx⟩ := hloc x
      exact Filter.mem_of_superset hN fun y hy ↦ (hNx y hy).mpr hx
  have hpre : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have h0_mem : (⟨0, le_rfl, zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ U := by
    intro q hq hqφ
    rw [hK0, Finset.mem_singleton] at hq
    subst hq
    rfl
  have hU_univ : U = Set.univ := hU_clopen.eq_univ ⟨_, h0_mem⟩
  have h1_mem : (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) ∈ U := hU_univ ▸ trivial
  have hc_mem : c.1 ∈ K 1 := by rw [hK1, Finset.mem_singleton]
  exact (h1_mem c.1 hc_mem c.2).symm

/-- Repaired Theorem 2 (`main.tex:287–294`): for `2 ≤ d`, regularity of `φ`, general position of
`φ`, and nonempty cells of `φ` and `ψ`, `laguerreDiagram φ = laguerreDiagram ψ` holds if and only
if `ψ` is the image of `φ` under `Metric.laguerreTransform lam c z` (with `-` signs) for some
`lam > 0`, `c`, `z`. Strictly generalizes `main.tex:288` by omitting the redundant `ψ.Countable`
assumption (countability follows automatically from `IsRegularSiteSet φ` and `φ ≃ ψ`). -/
theorem overparameterization_laguerre_hard {d : ℕ} (hd : 2 ≤ d)
    {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hφ_reg : IsRegularSiteSet φ)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty)
    (hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty) :
    Metric.laguerreDiagram φ = Metric.laguerreDiagram ψ ↔
      ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin d)) (z : ℝ),
        ψ = Metric.laguerreTransform lam c z '' φ := by
  constructor
  · intro hdiag
    obtain ⟨f, hf, _⟩ := unique_cell_equiv_of_laguerreDiagram_eq hφ_reg hφ_gp hφ_ne hψ_ne hdiag
    refine extract_laguerreTransform_of_connected f (TwoSiteAdj φ)
      (fun _ _ h ↦ twoSiteAdj_symm h)
      (reflTransGen_twoSiteAdj_of_isRegular_isGeneralPosition hd hφ_reg hφ_gp hφ_ne)
      (fun _ _ h ↦ edgeScale_spec_of_twoSiteAdj hφ_reg hφ_ne hψ_ne f hf h)
      (fun _ _ _ hab hac ↦
        edgeScale_eq_of_twoSiteAdj_same_center hd hφ_reg hφ_gp hφ_ne hψ_ne f hf hab hac)
  · rintro ⟨lam, hlam, c, z, rfl⟩
    exact (Metric.laguerreDiagram_image_laguerreTransform hlam c z φ).symm

/-- Indexed `ℕ`-family formulation of Theorem 2 (`main.tex:287–294`, repaired `-` signs),
strictly generalizing `main.tex:288` by omitting the redundant `ψ.Countable` hypothesis. -/
theorem overparameterization_laguerre_hard_indexed {d : ℕ} (hd : 2 ≤ d)
    (x : ℕ → EuclideanSpace ℝ (Fin d)) (h : ℕ → ℝ)
    {ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hφ_reg : IsRegularSiteSet (Set.range (fun i ↦ (x i, h i))))
    (hφ_gp : IsGeneralPositionSiteSet d (Set.range (fun i ↦ (x i, h i))))
    (hφ_ne : ∀ p ∈ Set.range (fun i ↦ (x i, h i)),
      (Metric.laguerreCell (Set.range (fun i ↦ (x i, h i))) p).Nonempty)
    (hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty) :
    Metric.laguerreDiagram (Set.range (fun i ↦ (x i, h i))) = Metric.laguerreDiagram ψ ↔
      ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin d)) (z : ℝ),
        ψ = Set.range (fun i ↦ (lam • x i + c,
          lam * h i - lam * (lam - 1) * ‖x i‖ ^ 2 - 2 * lam * ⟪x i, c⟫ + z)) := by
  rw [overparameterization_laguerre_hard hd hφ_reg hφ_gp hφ_ne hψ_ne]
  constructor
  · rintro ⟨lam, hlam, c, z, rfl⟩
    refine ⟨lam, hlam, c, z, ?_⟩
    ext q
    simp [Metric.laguerreTransform_apply]
  · rintro ⟨lam, hlam, c, z, rfl⟩
    refine ⟨lam, hlam, c, z, ?_⟩
    ext q
    simp [Metric.laguerreTransform_apply]

/-- Unconditional non-vacuity witness for Theorem 2 (`overparameterization_laguerre_hard` and
`overparameterization_laguerre_hard_indexed`): there exists an injective planar site family `φ`
satisfying regularity (`IsRegularSiteSet`), general position (`IsGeneralPositionSiteSet 2`), and
nonempty cells for all sites. -/
theorem overparameterization_laguerre_hard_nonvacuity :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ,
      Function.Injective (fun n ↦ (φ n).1) ∧
      (∀ n, 0 < (φ n).2) ∧
      IsRegularSiteSet (Set.range φ) ∧
      IsGeneralPositionSiteSet 2 (Set.range φ) ∧
      ∀ p ∈ Set.range φ, (Metric.laguerreCell (Set.range φ) p).Nonempty := by
  obtain ⟨φ, hinj, hpos, hreg, hgp, hne, _⟩ := overparameterization_laguerre_hard_counterexample
  exact ⟨φ, hinj, hpos, hreg, hgp, hne⟩

end StepFiveAndTheoremOne

end Papers.arxiv_2606_02065
end
