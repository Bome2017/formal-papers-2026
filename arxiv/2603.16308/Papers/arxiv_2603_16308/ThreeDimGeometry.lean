module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Trybus, "Three-Dimensional Affine
   Spatial Logics", arXiv:2603.16308, https://arxiv.org/abs/2603.16308. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_16308.SimplexFrame

import Mathlib.Data.Fin.VecNotation

/-!
# Three-Dimensional Basic Expressivity: Fan, Prism, Corner, and Frame

Formalizes Section 4 ("Basic expressivity", `main.tex:294-362`) of
Adam Trybus, *"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`):

* `IsDistinctHalfSpaces3D` (`hs_k`), `IsLine3D` (`line`), `IsCorner3D` (`corner`), `IsPrism3D`
  (`prism`), and `IsFan3D` (`fan`), together with `SpatialDef 3` proofs.
* `three_planes_classification`: Complete geometric classification of three pairwise-intersecting
  rational planes in `ℝ³` by their octant counts (8 = corner, 7 = prism, 6 = fan).
* `IsFrame3D` (`frame`, repaired to oriented rational tetrahedron) and
  `paper_frame_formula_counterexample` documenting the `main.tex:359-360` discrepancy.
-/

public section

namespace Papers.arxiv_2603_16308

open Set Matrix

section Basic3D

/-- Standard 3D oriented simplex frame:
`f 0 = {x > 0}`, `f 1 = {y > 0}`, `f 2 = {z > 0}`, `f 3 = {x + y + z < 1}`. -/
def stdFrame3 : Fin 4 → ROQ 3 :=
  stdSimplexFrame 3 (by decide)

theorem isOrientedSimplex_stdFrame3 : IsOrientedSimplex stdFrame3 :=
  isOrientedSimplex_stdSimplexFrame (by decide)

theorem ratDot3_apply (a : Fin 3 → ℚ) (p : EuclideanSpace ℝ (Fin 3)) :
    ratDot a p = (a 0 : ℝ) * p 0 + (a 1 : ℝ) * p 1 + (a 2 : ℝ) * p 2 := by
  rw [ratDot_eq_sum, Fin.sum_univ_three]

theorem stdFrame3_zero :
    stdFrame3 0 =
      ROQ.rationalHalfSpace ![1, 0, 0] (by intro h; have := congrFun h 0; simp at this) 0 := by
  apply SetLike.coe_injective
  have h0 : stdFrame3 0 = stdSimplexFrame 3 (by decide) (0 : Fin 3).castSucc := rfl
  rw [h0, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]

theorem stdFrame3_one :
    stdFrame3 1 =
      ROQ.rationalHalfSpace ![0, 1, 0] (by intro h; have := congrFun h 1; simp at this) 0 := by
  apply SetLike.coe_injective
  have h1 : stdFrame3 1 = stdSimplexFrame 3 (by decide) (1 : Fin 3).castSucc := rfl
  rw [h1, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]

theorem stdFrame3_two :
    stdFrame3 2 =
      ROQ.rationalHalfSpace ![0, 0, 1] (by intro h; have := congrFun h 2; simp at this) 0 := by
  apply SetLike.coe_injective
  have h2 : stdFrame3 2 = stdSimplexFrame 3 (by decide) (2 : Fin 3).castSucc := rfl
  rw [h2, stdSimplexFrame_castSucc, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]

theorem stdFrame3_three :
    stdFrame3 3 =
      ROQ.rationalHalfSpace ![-1, -1, -1]
        (by intro h; have := congrFun h 0; simp at this) (-1) := by
  apply SetLike.coe_injective
  have h3 : stdFrame3 3 = stdSimplexFrame 3 (by decide) (Fin.last 3) := rfl
  rw [h3, stdSimplexFrame_last, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
  ext p
  simp [mem_rationalHalfSpaceSet_iff, ratDot3_apply]

/-- `k` rational half-spaces in `M³` with pairwise distinct bounding planes (`hs_k`,
`main.tex:296-297`, excluding `⊥` and `⊤`). -/
def IsDistinctHalfSpaces3D {k : ℕ} (hs : Fin k → ROQ 3) : Prop :=
  (∀ i, ROQ.IsRationalHalfSpace (hs i)) ∧
    ∀ i j, i ≠ j → hs i ≠ hs j ∧ hs i ≠ (hs j)ᶜ

theorem spatialDef_isDistinctHalfSpaces3D {k : ℕ} {α : Type*} (idx : Fin k → α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsDistinctHalfSpaces3D (fun i => v (idx i))) := by
  have h1 := spatialDef_forall_finite (n := 3) fun i => spatialDef_isRationalHalfSpace (idx i)
  have h2 : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∀ i j : Fin k, i ≠ j → v (idx i) ≠ v (idx j) ∧ v (idx i) ≠ (v (idx j))ᶜ) := by
    refine spatialDef_forall_finite fun i => spatialDef_forall_finite fun j => ?_
    by_cases hij : i = j
    · subst hij
      exact spatialDef_congr spatialDef_true (fun _ => by simp)
    · have hne := (spatialDef_eq (n := 3) (idx i) (idx j)).not
      have hnec := (spatialDef_eq_compl (n := 3) (idx i) (idx j)).not
      exact spatialDef_congr (hne.and hnec) (fun _ => by simp [hij])
  exact h1.and h2

/-- Two rational half-spaces in `M³` whose bounding planes meet in a single line (`line`,
`main.tex:301`). -/
def IsLine3D (y₁ y₂ : ROQ 3) : Prop :=
  IsIntersectingHalfSpaces y₁ y₂

theorem spatialDef_isLine3D {α : Type*} (i j : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsLine3D (v i) (v j)) :=
  spatialDef_isIntersectingHalfSpaces (n := 3) i j

/-- Algebraic characterization of `IsLine3D`: two rational half-spaces in `ℝ³` satisfy
`IsLine3D` if and only if their normal vectors are not proportional (i.e. linearly independent). -/
theorem isLine3D_iff {a₁ a₂ : Fin 3 → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : ℚ) :
    IsLine3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂) ↔
      ¬ ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ := by
  unfold IsLine3D
  rw [isIntersectingHalfSpaces_iff]
  have h1 : ROQ.IsRationalHalfSpace (ROQ.rationalHalfSpace a₁ ha₁ c₁) :=
    ROQ.isRationalHalfSpace_rationalHalfSpace a₁ ha₁ c₁
  have h2 : ROQ.IsRationalHalfSpace (ROQ.rationalHalfSpace a₂ ha₂ c₂) :=
    ROQ.isRationalHalfSpace_rationalHalfSpace a₂ ha₂ c₂
  rw [← parallelOrSameBoundary_iff ha₁ ha₂ c₁ c₂, isParallelHalfSpaces_mem_iff]
  constructor
  · rintro ⟨_, _, h11, h10, h01, h00⟩ (⟨_, _, _, _, hdisj⟩ | heq | hcompl)
    · rcases hdisj with h | h | h | h
      · exact h11 h
      · exact h10 h
      · exact h01 h
      · exact h00 h
    · exact h10 (by rw [heq, inf_compl_eq_bot])
    · exact h11 (by rw [hcompl, compl_inf_eq_bot])
  · intro hnot
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · intro hdisj
      apply hnot
      by_cases heq : ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂
      · exact Or.inr (Or.inl heq)
      · by_cases hc : ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ
        · exact Or.inr (Or.inr hc)
        · exact Or.inl ⟨h1, h2, heq, hc, Or.inl hdisj⟩
    · intro hdisj
      apply hnot
      by_cases heq : ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂
      · exact Or.inr (Or.inl heq)
      · by_cases hc : ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ
        · exact Or.inr (Or.inr hc)
        · exact Or.inl ⟨h1, h2, heq, hc, Or.inr (Or.inl hdisj)⟩
    · intro hdisj
      apply hnot
      by_cases heq : ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂
      · exact Or.inr (Or.inl heq)
      · by_cases hc : ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ
        · exact Or.inr (Or.inr hc)
        · exact Or.inl ⟨h1, h2, heq, hc, Or.inr (Or.inr (Or.inl hdisj))⟩
    · intro hdisj
      apply hnot
      by_cases heq : ROQ.rationalHalfSpace a₁ ha₁ c₁ = ROQ.rationalHalfSpace a₂ ha₂ c₂
      · exact Or.inr (Or.inl heq)
      · by_cases hc : ROQ.rationalHalfSpace a₁ ha₁ c₁ = (ROQ.rationalHalfSpace a₂ ha₂ c₂)ᶜ
        · exact Or.inr (Or.inr hc)
        · exact Or.inl ⟨h1, h2, heq, hc, Or.inr (Or.inr (Or.inr hdisj))⟩

/-- Three rational half-spaces in `M³` whose bounding planes pairwise intersect in lines
(`main.tex:303`). -/
def PairwiseLines3D (y₁ y₂ y₃ : ROQ 3) : Prop :=
  IsLine3D y₁ y₂ ∧ IsLine3D y₁ y₃ ∧ IsLine3D y₂ y₃

/-- Signed octant intersection of three regions in `ROQ 3`. -/
def octant3 (y₁ y₂ y₃ : ROQ 3) (σ : Fin 3 → Bool) : ROQ 3 :=
  Finset.univ.inf fun i : Fin 3 => if σ i then ![y₁, y₂, y₃] i else (![y₁, y₂, y₃] i)ᶜ

/-- Corner configuration (`main.tex:322, 332`, corrected): all 8 octants nonempty (0 empty). -/
def IsCorner3D (y₁ y₂ y₃ : ROQ 3) : Prop :=
  PairwiseLines3D y₁ y₂ y₃ ∧ ∀ σ : Fin 3 → Bool, octant3 y₁ y₂ y₃ σ ≠ ⊥

/-- Prism configuration (`main.tex:315, 336-341`, corrected): exactly 1 empty octant
(7 nonempty). -/
def IsPrism3D (y₁ y₂ y₃ : ROQ 3) : Prop :=
  PairwiseLines3D y₁ y₂ y₃ ∧
    ∃ σ₀ : Fin 3 → Bool, octant3 y₁ y₂ y₃ σ₀ = ⊥ ∧ ∀ σ ≠ σ₀, octant3 y₁ y₂ y₃ σ ≠ ⊥

/-- Fan configuration (`main.tex:307, 342-356`, corrected): exactly 2 empty octants (6 nonempty). -/
def IsFan3D (y₁ y₂ y₃ : ROQ 3) : Prop :=
  PairwiseLines3D y₁ y₂ y₃ ∧
    ∃ σ₁ σ₂ : Fin 3 → Bool, σ₁ ≠ σ₂ ∧
      octant3 y₁ y₂ y₃ σ₁ = ⊥ ∧ octant3 y₁ y₂ y₃ σ₂ = ⊥ ∧
      ∀ σ : Fin 3 → Bool, σ ≠ σ₁ → σ ≠ σ₂ → octant3 y₁ y₂ y₃ σ ≠ ⊥

/-- First-order definability of `PairwiseLines3D` in `M³`. -/
theorem spatialDef_pairwiseLines3D {α : Type*} (i₁ i₂ i₃ : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => PairwiseLines3D (v i₁) (v i₂) (v i₃)) :=
  (spatialDef_isLine3D i₁ i₂).and ((spatialDef_isLine3D i₁ i₃).and (spatialDef_isLine3D i₂ i₃))

private theorem spatialDef_octant3_ne_bot {α : Type*} (i₁ i₂ i₃ : α) (σ : Fin 3 → Bool) :
    SpatialDef 3 (fun v : α → ROQ 3 => octant3 (v i₁) (v i₂) (v i₃) σ ≠ ⊥) := by
  have h := (spatialDef_signedInf_ne_bot (n := 3) σ).comp ![i₁, i₂, i₃]
  refine spatialDef_congr h (fun v => ?_)
  have hvec : ∀ k : Fin 3, v (![i₁, i₂, i₃] k) = ![v i₁, v i₂, v i₃] k := fun k => by
    fin_cases k <;> rfl
  simp only [octant3, Function.comp_apply, hvec]

/-- First-order definability of `IsCorner3D` in `M³`. -/
theorem spatialDef_isCorner3D {α : Type*} (i₁ i₂ i₃ : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsCorner3D (v i₁) (v i₂) (v i₃)) :=
  (spatialDef_pairwiseLines3D i₁ i₂ i₃).and
    (spatialDef_forall_finite fun σ => spatialDef_octant3_ne_bot i₁ i₂ i₃ σ)

/-- First-order definability of `IsPrism3D` in `M³`. -/
theorem spatialDef_isPrism3D {α : Type*} (i₁ i₂ i₃ : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsPrism3D (v i₁) (v i₂) (v i₃)) := by
  have hex : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ σ₀ : Fin 3 → Bool, octant3 (v i₁) (v i₂) (v i₃) σ₀ = ⊥ ∧
        ∀ σ ≠ σ₀, octant3 (v i₁) (v i₂) (v i₃) σ ≠ ⊥) := by
    refine spatialDef_exists_finite fun σ₀ => ?_
    have hbot : SpatialDef 3 (fun v : α → ROQ 3 => octant3 (v i₁) (v i₂) (v i₃) σ₀ = ⊥) :=
      spatialDef_congr (spatialDef_octant3_ne_bot i₁ i₂ i₃ σ₀).not (fun _ => not_not)
    refine hbot.and (spatialDef_forall_finite fun σ => ?_)
    by_cases hσ : σ = σ₀
    · subst hσ; exact spatialDef_congr spatialDef_true (fun _ => by simp)
    · exact spatialDef_congr (spatialDef_octant3_ne_bot i₁ i₂ i₃ σ) (fun _ => by simp [hσ])
  exact (spatialDef_pairwiseLines3D i₁ i₂ i₃).and hex

/-- First-order definability of `IsFan3D` in `M³`. -/
theorem spatialDef_isFan3D {α : Type*} (i₁ i₂ i₃ : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsFan3D (v i₁) (v i₂) (v i₃)) := by
  have hex : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ σ₁ σ₂ : Fin 3 → Bool, σ₁ ≠ σ₂ ∧
        octant3 (v i₁) (v i₂) (v i₃) σ₁ = ⊥ ∧ octant3 (v i₁) (v i₂) (v i₃) σ₂ = ⊥ ∧
        ∀ σ : Fin 3 → Bool, σ ≠ σ₁ → σ ≠ σ₂ → octant3 (v i₁) (v i₂) (v i₃) σ ≠ ⊥) := by
    refine spatialDef_exists_finite fun σ₁ => spatialDef_exists_finite fun σ₂ => ?_
    by_cases h12 : σ₁ = σ₂
    · exact spatialDef_congr spatialDef_false (fun _ => by simp [h12])
    · have hbot1 : SpatialDef 3 (fun v : α → ROQ 3 => octant3 (v i₁) (v i₂) (v i₃) σ₁ = ⊥) :=
        spatialDef_congr (spatialDef_octant3_ne_bot i₁ i₂ i₃ σ₁).not (fun _ => not_not)
      have hbot2 : SpatialDef 3 (fun v : α → ROQ 3 => octant3 (v i₁) (v i₂) (v i₃) σ₂ = ⊥) :=
        spatialDef_congr (spatialDef_octant3_ne_bot i₁ i₂ i₃ σ₂).not (fun _ => not_not)
      have hrest : SpatialDef 3 (fun v : α → ROQ 3 =>
          ∀ σ : Fin 3 → Bool, σ ≠ σ₁ → σ ≠ σ₂ → octant3 (v i₁) (v i₂) (v i₃) σ ≠ ⊥) := by
        refine spatialDef_forall_finite fun σ => ?_
        by_cases h1 : σ = σ₁
        · subst h1; exact spatialDef_congr spatialDef_true (fun _ => by simp)
        · by_cases h2 : σ = σ₂
          · subst h2; exact spatialDef_congr spatialDef_true (fun _ => by simp)
          · exact spatialDef_congr (spatialDef_octant3_ne_bot i₁ i₂ i₃ σ)
              (fun _ => by simp [h1, h2])
      exact spatialDef_congr (hbot1.and (hbot2.and hrest)) (fun _ => by simp [h12])
  exact (spatialDef_pairwiseLines3D i₁ i₂ i₃).and hex

/-- `IsCorner3D` is equivalent to `IsNCorner` for three regions in `M³`. -/
theorem isCorner3D_iff_isNCorner {y₁ y₂ y₃ : ROQ 3} :
    IsCorner3D y₁ y₂ y₃ ↔ IsNCorner ![y₁, y₂, y₃] := by
  rw [isNCorner_iff]
  constructor
  · rintro ⟨⟨h12, h13, _⟩, hall⟩
    have h12' := (isIntersectingHalfSpaces_iff y₁ y₂).mp h12
    have h13' := (isIntersectingHalfSpaces_iff y₁ y₃).mp h13
    refine ⟨fun i => by
      fin_cases i
      · exact h12'.1
      · exact h12'.2.1
      · exact h13'.2.1, hall⟩
  · rintro ⟨hhs, hall⟩
    have hpair : ∀ (a b c : ROQ 3),
        (∀ σ : Fin 3 → Bool,
          Finset.univ.inf (fun k : Fin 3 => if σ k then ![a, b, c] k else (![a, b, c] k)ᶜ) ≠ ⊥) →
        ROQ.IsRationalHalfSpace a → ROQ.IsRationalHalfSpace b →
        IsLine3D a b := by
      intro a b c ho ha hb
      have hne : ∀ (b₁ b₂ : Bool),
          (if b₁ then a else aᶜ) ⊓ (if b₂ then b else bᶜ) ≠ ⊥ := by
        intro b₁ b₂ h0
        apply ho ![b₁, b₂, true]
        have hle : Finset.univ.inf (fun k : Fin 3 =>
            if ![b₁, b₂, true] k then ![a, b, c] k else (![a, b, c] k)ᶜ) ≤
            (if b₁ then a else aᶜ) ⊓ (if b₂ then b else bᶜ) :=
          le_inf (Finset.inf_le (f := fun k : Fin 3 =>
              if ![b₁, b₂, true] k then ![a, b, c] k else (![a, b, c] k)ᶜ) (Finset.mem_univ 0))
            (Finset.inf_le (f := fun k : Fin 3 =>
              if ![b₁, b₂, true] k then ![a, b, c] k else (![a, b, c] k)ᶜ) (Finset.mem_univ 1))
        exact le_bot_iff.mp (hle.trans_eq h0)
      exact (isIntersectingHalfSpaces_iff a b).mpr
        ⟨ha, hb, hne true true, hne true false, hne false true, hne false false⟩
    refine ⟨⟨hpair y₁ y₂ y₃ hall (hhs 0) (hhs 1),
      hpair y₁ y₃ y₂ (fun σ => by
        have h := hall ![σ 0, σ 2, σ 1]
        intro h0; apply h
        have heq : (Finset.univ.inf fun k : Fin 3 =>
            if ![σ 0, σ 2, σ 1] k then ![y₁, y₂, y₃] k else (![y₁, y₂, y₃] k)ᶜ) =
            Finset.univ.inf (fun k : Fin 3 =>
              if σ k then ![y₁, y₃, y₂] k else (![y₁, y₃, y₂] k)ᶜ) := by
          apply SetLike.coe_injective
          simp only [ROQ.coe_finset_inf]
          ext p
          simp only [mem_iInter, Finset.mem_univ, forall_const]
          constructor <;> intro h k <;> fin_cases k
          · exact h 0
          · exact h 2
          · exact h 1
          · exact h 0
          · exact h 2
          · exact h 1
        rw [heq]; exact h0) (hhs 0) (hhs 2),
      hpair y₂ y₃ y₁ (fun σ => by
        have h := hall ![σ 2, σ 0, σ 1]
        intro h0; apply h
        have heq : (Finset.univ.inf fun k : Fin 3 =>
            if ![σ 2, σ 0, σ 1] k then ![y₁, y₂, y₃] k else (![y₁, y₂, y₃] k)ᶜ) =
            Finset.univ.inf (fun k : Fin 3 =>
              if σ k then ![y₂, y₃, y₁] k else (![y₂, y₃, y₁] k)ᶜ) := by
          apply SetLike.coe_injective
          simp only [ROQ.coe_finset_inf]
          ext p
          simp only [mem_iInter, Finset.mem_univ, forall_const]
          constructor <;> intro h k <;> fin_cases k
          · exact h 1
          · exact h 2
          · exact h 0
          · exact h 2
          · exact h 0
          · exact h 1
        rw [heq]; exact h0) (hhs 1) (hhs 2)⟩, hall⟩

/-- If `a₁, a₂ : Fin 3 → ℚ` are not proportional, then the map
`x ↦ (ratDot a₁ x, ratDot a₂ x)` is surjective onto `ℝ × ℝ`. -/
theorem ratDot_pair_surjective {a₁ a₂ : Fin 3 → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hnp : ¬ ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁) (u v : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 3), ratDot a₁ x = u ∧ ratDot a₂ x = v := by
  have hnot_colR : ∀ r : ℝ, ∃ w : EuclideanSpace ℝ (Fin 3), ratDot a₂ w ≠ r * ratDot a₁ w := by
    intro r
    by_contra hall; push Not at hall
    have hex_i : ∃ i : Fin 3, a₁ i ≠ 0 := by
      by_contra h0; push Not at h0; exact ha₁ (funext h0)
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hcoeff : ∀ j : Fin 3, (a₂ j : ℝ) = r * (a₁ j : ℝ) := by
      intro j
      have hj := hall (WithLp.toLp 2 (fun k : Fin 3 => if k = j then (1 : ℝ) else 0))
      have hd : ∀ (a : Fin 3 → ℚ),
          ratDot a (WithLp.toLp 2 (fun k : Fin 3 => if k = j then (1 : ℝ) else 0)) = (a j : ℝ) := by
        intro a; rw [ratDot_eq_sum]
        have hterm : ∀ k : Fin 3, (a k : ℝ) *
            (WithLp.toLp 2 (fun l : Fin 3 => if l = j then (1 : ℝ) else 0)) k =
            if k = j then (a k : ℝ) else 0 := by
          intro k; by_cases hk : k = j <;> simp [hk]
        simp [hterm]
      simpa [hd] using hj
    let q : ℚ := a₂ i₀ / a₁ i₀
    have hqr : (q : ℝ) = r := by
      have hi₀R : (a₁ i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hi₀
      rw [show (q : ℝ) = (a₂ i₀ : ℝ) / (a₁ i₀ : ℝ) by simp [q]]
      rw [hcoeff i₀, mul_div_cancel_right₀ _ hi₀R]
    have ha_eq : a₂ = q • a₁ := funext fun j => by exact_mod_cast (hqr.symm ▸ hcoeff j)
    have hq_ne : q ≠ 0 := by
      intro h0; rw [h0, zero_smul] at ha_eq; exact ha₂ ha_eq
    exact hnp ⟨q, hq_ne, ha_eq⟩
  obtain ⟨u₁, hu₁⟩ := exists_ratDot_eq_one ha₁
  obtain ⟨w, hw⟩ := hnot_colR (ratDot a₂ u₁)
  let w₂ : EuclideanSpace ℝ (Fin 3) := w - (ratDot a₁ w) • u₁
  have hw₂_1 : ratDot a₁ w₂ = 0 := by
    dsimp only [w₂]
    rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₁ w • u₁) = (-ratDot a₁ w) • u₁ by simp,
      ratDot_smul, hu₁]; ring
  have hw₂_2 : ratDot a₂ w₂ ≠ 0 := by
    dsimp only [w₂]
    rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₁ w • u₁) = (-ratDot a₁ w) • u₁ by simp,
      ratDot_smul]
    intro h0; apply hw; linarith
  let e₂ : EuclideanSpace ℝ (Fin 3) := (ratDot a₂ w₂)⁻¹ • w₂
  have he₂_1 : ratDot a₁ e₂ = 0 := by rw [ratDot_smul, hw₂_1, mul_zero]
  have he₂_2 : ratDot a₂ e₂ = 1 := by rw [ratDot_smul, inv_mul_cancel₀ hw₂_2]
  let e₁ : EuclideanSpace ℝ (Fin 3) := u₁ - (ratDot a₂ u₁) • e₂
  have he₁_1 : ratDot a₁ e₁ = 1 := by
    dsimp only [e₁]
    rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₂ u₁ • e₂) = (-ratDot a₂ u₁) • e₂ by simp,
      ratDot_smul, hu₁, he₂_1]; ring
  have he₁_2 : ratDot a₂ e₁ = 0 := by
    dsimp only [e₁]
    rw [sub_eq_add_neg, ratDot_add, show -(ratDot a₂ u₁ • e₂) = (-ratDot a₂ u₁) • e₂ by simp,
      ratDot_smul, he₂_2]; ring
  refine ⟨u • e₁ + v • e₂, ?_, ?_⟩
  · rw [ratDot_add, ratDot_smul, ratDot_smul, he₁_1, he₂_1]; ring
  · rw [ratDot_add, ratDot_smul, ratDot_smul, he₁_2, he₂_2]; ring

/-- Cross product of two non-proportional nonzero rational vectors in `ℚ³` is nonzero and
orthogonal to both. -/
private theorem cross_product_orth_ne_zero {a₁ a₂ : Fin 3 → ℚ} (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hnp : ¬ ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁) :
    ∃ w : Fin 3 → ℚ, w ≠ 0 ∧ (∑ j : Fin 3, a₁ j * w j = 0) ∧ (∑ j : Fin 3, a₂ j * w j = 0) := by
  let w : Fin 3 → ℚ := ![a₁ 1 * a₂ 2 - a₁ 2 * a₂ 1,
    a₁ 2 * a₂ 0 - a₁ 0 * a₂ 2, a₁ 0 * a₂ 1 - a₁ 1 * a₂ 0]
  refine ⟨w, ?_, by simp [w, Fin.sum_univ_three]; ring, by simp [w, Fin.sum_univ_three]; ring⟩
  intro h0
  have hc0 : a₁ 1 * a₂ 2 = a₁ 2 * a₂ 1 := sub_eq_zero.mp (congrFun h0 0)
  have hc1 : a₁ 2 * a₂ 0 = a₁ 0 * a₂ 2 := sub_eq_zero.mp (congrFun h0 1)
  have hc2 : a₁ 0 * a₂ 1 = a₁ 1 * a₂ 0 := sub_eq_zero.mp (congrFun h0 2)
  have hcol : ∀ q : ℚ, (∀ j : Fin 3, a₂ j = q * a₁ j) → False := fun q hq => by
    have ha_eq : a₂ = q • a₁ := funext hq
    have hq_ne : q ≠ 0 := fun hq0 => ha₂ (by rw [ha_eq, hq0, zero_smul])
    exact hnp ⟨q, hq_ne, ha_eq⟩
  by_cases h0ne : a₁ 0 ≠ 0
  · refine hcol (a₂ 0 / a₁ 0) fun j => ?_
    fin_cases j
    · change a₂ 0 = a₂ 0 / a₁ 0 * a₁ 0; rw [div_mul_cancel₀ _ h0ne]
    · change a₂ 1 = a₂ 0 / a₁ 0 * a₁ 1; field_simp [h0ne]; linarith
    · change a₂ 2 = a₂ 0 / a₁ 0 * a₁ 2; field_simp [h0ne]; linarith
  · by_cases h1ne : a₁ 1 ≠ 0
    · refine hcol (a₂ 1 / a₁ 1) fun j => ?_
      fin_cases j
      · change a₂ 0 = a₂ 1 / a₁ 1 * a₁ 0; field_simp [h1ne]; linarith
      · change a₂ 1 = a₂ 1 / a₁ 1 * a₁ 1; rw [div_mul_cancel₀ _ h1ne]
      · change a₂ 2 = a₂ 1 / a₁ 1 * a₁ 2; field_simp [h1ne]; linarith
    · have h2ne : a₁ 2 ≠ 0 := by
        push Not at h0ne h1ne
        intro h2; exact ha₁ (funext fun j => by fin_cases j <;> assumption)
      refine hcol (a₂ 2 / a₁ 2) fun j => ?_
      fin_cases j
      · change a₂ 0 = a₂ 2 / a₁ 2 * a₁ 0; field_simp [h2ne]; linarith
      · change a₂ 1 = a₂ 2 / a₁ 2 * a₁ 1; field_simp [h2ne]; linarith
      · change a₂ 2 = a₂ 2 / a₁ 2 * a₁ 2; rw [div_mul_cancel₀ _ h2ne]

/-- Complete geometric classification of three pairwise-intersecting planes in `ℝ³`
(`main.tex:305-356`):
* `IsCorner3D` (8 domains, 0 empty) iff the three bounding planes meet in a unique point;
* `IsPrism3D` (7 domains, 1 empty) iff the triple intersection of bounding planes is empty;
* `IsFan3D` (6 domains, 2 empty) iff the three bounding planes share a common line;
* Exactly one of `IsCorner3D`, `IsPrism3D`, `IsFan3D` holds. -/
theorem three_planes_classification {y₁ y₂ y₃ : ROQ 3} (hpw : PairwiseLines3D y₁ y₂ y₃) :
    (IsCorner3D y₁ y₂ y₃ ↔
      ∃! p : EuclideanSpace ℝ (Fin 3),
        p ∈ frontier (y₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y₂ : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier (y₃ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (IsPrism3D y₁ y₂ y₃ ↔
      frontier (y₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier (y₂ : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier (y₃ : Set (EuclideanSpace ℝ (Fin 3))) = ∅) ∧
    (IsFan3D y₁ y₂ y₃ ↔
      frontier (y₁ : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier (y₂ : Set (EuclideanSpace ℝ (Fin 3))) ⊆
        frontier (y₃ : Set (EuclideanSpace ℝ (Fin 3)))) ∧
    (IsCorner3D y₁ y₂ y₃ ∨ IsPrism3D y₁ y₂ y₃ ∨ IsFan3D y₁ y₂ y₃) := by
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp
    ((isIntersectingHalfSpaces_iff y₁ y₂).mp hpw.1).1
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp
    ((isIntersectingHalfSpaces_iff _ y₂).mp hpw.1).2.1
  obtain ⟨a₃, ha₃, c₃, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp
    ((isIntersectingHalfSpaces_iff _ y₃).mp hpw.2.1).2.1
  have hnp12 : ¬ ∃ q : ℚ, q ≠ 0 ∧ a₂ = q • a₁ := (isLine3D_iff ha₁ ha₂ c₁ c₂).mp hpw.1
  have hnp13 : ¬ ∃ q : ℚ, q ≠ 0 ∧ a₃ = q • a₁ := (isLine3D_iff ha₁ ha₃ c₁ c₃).mp hpw.2.1
  have hnp23 : ¬ ∃ q : ℚ, q ≠ 0 ∧ a₃ = q • a₂ := (isLine3D_iff ha₂ ha₃ c₂ c₃).mp hpw.2.2
  let aVec : Fin 3 → (Fin 3 → ℚ) := ![a₁, a₂, a₃]
  have haVec : ∀ i : Fin 3, aVec i ≠ 0 := fun i => by fin_cases i <;> assumption
  let cVec : Fin 3 → ℚ := ![c₁, c₂, c₃]
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of aVec
  have hfr1 : frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) =
      rationalHyperplane a₁ c₁ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₁ c₁]
  have hfr2 : frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) =
      rationalHyperplane a₂ c₂ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₂ c₂]
  have hfr3 : frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) =
      rationalHyperplane a₃ c₃ := by
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet ha₃ c₃]
  have hfun : ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂,
      ROQ.rationalHalfSpace a₃ ha₃ c₃] =
      fun i : Fin 3 => ROQ.rationalHalfSpace (aVec i) (haVec i) (cVec i) := by
    funext i; fin_cases i <;> rfl
  -- Helper: octant nonemptiness in terms of real dot products.
  have hoct_ne : ∀ σ : Fin 3 → Bool,
      octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
        (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ ≠ ⊥ ↔
      ∃ x : EuclideanSpace ℝ (Fin 3),
        (if σ 0 then (c₁ : ℝ) < ratDot a₁ x else ratDot a₁ x < (c₁ : ℝ)) ∧
        (if σ 1 then (c₂ : ℝ) < ratDot a₂ x else ratDot a₂ x < (c₂ : ℝ)) ∧
        (if σ 2 then (c₃ : ℝ) < ratDot a₃ x else ratDot a₃ x < (c₃ : ℝ)) := by
    intro σ
    have hmem_bit : ∀ (b : Bool) (a : Fin 3 → ℚ) (ha : a ≠ 0) (c : ℚ)
        (x : EuclideanSpace ℝ (Fin 3)),
        x ∈ ((if b then ROQ.rationalHalfSpace a ha c else (ROQ.rationalHalfSpace a ha c)ᶜ :
            ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ↔
          if b then (c : ℝ) < ratDot a x else ratDot a x < (c : ℝ) := by
      intro b a ha c x
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_neg_left, Rat.cast_neg]
        constructor <;> intro h <;> linarith
      · simp only [↓reduceIte, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff]
    rw [octant3, ROQ.ne_bot_iff_nonempty, ROQ.coe_finset_inf]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x, ?_, ?_, ?_⟩
      · exact (hmem_bit (σ 0) a₁ ha₁ c₁ x).mp (mem_iInter₂.mp hx 0 (Finset.mem_univ 0))
      · exact (hmem_bit (σ 1) a₂ ha₂ c₂ x).mp (mem_iInter₂.mp hx 1 (Finset.mem_univ 1))
      · exact (hmem_bit (σ 2) a₃ ha₃ c₃ x).mp (mem_iInter₂.mp hx 2 (Finset.mem_univ 2))
    · rintro ⟨x, h0, h1, h2⟩
      refine ⟨x, mem_iInter₂.mpr fun i _ => ?_⟩
      fin_cases i
      · exact (hmem_bit (σ 0) a₁ ha₁ c₁ x).mpr h0
      · exact (hmem_bit (σ 1) a₂ ha₂ c₂ x).mpr h1
      · exact (hmem_bit (σ 2) a₃ ha₃ c₃ x).mpr h2
  -- Case split on `A.det ≠ 0` vs `A.det = 0`.
  by_cases hdet : A.det ≠ 0
  · -- Case 1: Corner!
    have hcorN : IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁, ROQ.rationalHalfSpace a₂ ha₂ c₂,
        ROQ.rationalHalfSpace a₃ ha₃ c₃] := by
      rw [hfun, isNCorner_iff_det_ne_zero haVec cVec]; exact hdet
    have hcor : IsCorner3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
        (ROQ.rationalHalfSpace a₃ ha₃ c₃) := isCorner3D_iff_isNCorner.mpr hcorN
    have huniq : ∃! p : EuclideanSpace ℝ (Fin 3),
        p ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) ∩
          frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) := by
      refine ⟨ratPoint (A⁻¹.mulVec cVec), ?_, ?_⟩
      · have h := isNCorner_unique_point haVec cVec (hfun ▸ hcorN) (ratPoint (A⁻¹.mulVec cVec))
        have hall := h.mpr rfl
        exact ⟨⟨hall 0, hall 1⟩, hall 2⟩
      · intro x ⟨⟨hx1, hx2⟩, hx3⟩
        have h := isNCorner_unique_point haVec cVec (hfun ▸ hcorN) x
        exact h.mp fun i => by fin_cases i <;> assumption
    have hnot_prism : ¬ IsPrism3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) := by
      rintro ⟨_, σ₀, h0, _⟩; exact hcor.2 σ₀ h0
    have hnot_fan : ¬ IsFan3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
        (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) := by
      rintro ⟨_, σ₁, _, _, h1, _, _⟩; exact hcor.2 σ₁ h1
    have hnot_empty :
        frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
        frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) :
          Set (EuclideanSpace ℝ (Fin 3))) ≠ ∅ := by
      obtain ⟨p, hp, _⟩ := huniq
      exact Set.nonempty_iff_ne_empty.mp ⟨p, hp⟩
    have hnot_sub :
        ¬ (frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) :
            Set (EuclideanSpace ℝ (Fin 3)))) := by
      intro hsub
      obtain ⟨p, hp, hp_uniq⟩ := huniq
      obtain ⟨w, hw_ne, hw1, hw2⟩ := cross_product_orth_ne_zero ha₁ ha₂ hnp12
      let p' : EuclideanSpace ℝ (Fin 3) := p + ratPoint w
      have hp'1 : p' ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) := by
        rw [hfr1, mem_rationalHyperplane_iff, ratDot_add, ratDot_ratPoint, hw1, Rat.cast_zero,
          add_zero]
        exact (mem_rationalHyperplane_iff _ _ _).mp (hfr1 ▸ hp.1.1)
      have hp'2 : p' ∈ frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) := by
        rw [hfr2, mem_rationalHyperplane_iff, ratDot_add, ratDot_ratPoint, hw2, Rat.cast_zero,
          add_zero]
        exact (mem_rationalHyperplane_iff _ _ _).mp (hfr2 ▸ hp.1.2)
      have hp'3 : p' ∈ frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) :=
        hsub ⟨hp'1, hp'2⟩
      have hp'_eq : p' = p := hp_uniq p' ⟨⟨hp'1, hp'2⟩, hp'3⟩
      have hw0 : ratPoint w = 0 := by
        have : p + ratPoint w = p + 0 := by simpa [p'] using hp'_eq
        exact add_left_cancel this
      apply hw_ne
      funext i
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hw0
      simp only [ratPoint_apply, PiLp.zero_apply] at this
      exact_mod_cast this
    exact ⟨⟨fun _ => huniq, fun _ => hcor⟩,
      ⟨fun h => (hnot_prism h).elim, fun h => (hnot_empty h).elim⟩,
      ⟨fun h => (hnot_fan h).elim, fun h => (hnot_sub h).elim⟩, Or.inl hcor⟩
  · -- Case 2: `A.det = 0`, so `a₃ = α • a₁ + β • a₂` with `α ≠ 0` and `β ≠ 0`.
    push Not at hdet
    have hdep : ∃ lam : Fin 3 → ℚ, lam ≠ 0 ∧ A.transpose.mulVec lam = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mpr (by rw [Matrix.det_transpose, hdet])
    obtain ⟨lam, hlam_ne, hlam_mul⟩ := hdep
    have hlin : lam 0 • a₁ + lam 1 • a₂ + lam 2 • a₃ = 0 := by
      funext j
      have hj := congrFun hlam_mul j
      simpa [A, aVec, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_three,
        mul_comm] using hj
    have hlam2 : lam 2 ≠ 0 := by
      intro h2
      rw [h2, zero_smul, add_zero] at hlin
      by_cases h1 : lam 1 = 0
      · rw [h1, zero_smul, add_zero] at hlin
        have h0 : lam 0 = 0 := by
          by_contra h0
          have : a₁ = 0 := (smul_eq_zero.mp hlin).resolve_left h0
          exact ha₁ this
        exact hlam_ne (funext fun i => by fin_cases i <;> assumption)
      · apply hnp12
        refine ⟨-(lam 0 / lam 1), ?_, ?_⟩
        · intro h0
          have hl0 : lam 0 = 0 := by
            have := neg_eq_zero.mp h0
            exact (div_eq_zero_iff.mp this).resolve_right h1
          rw [hl0, zero_smul, zero_add] at hlin
          exact ha₂ ((smul_eq_zero.mp hlin).resolve_left h1)
        · funext j
          have hj := congrFun hlin j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, neg_mul] at hj ⊢
          field_simp [h1]
          linarith
    let α : ℚ := -(lam 0 / lam 2)
    let β : ℚ := -(lam 1 / lam 2)
    have ha3_eq : a₃ = α • a₁ + β • a₂ := by
      funext j
      have hj := congrFun hlin j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, α, β] at hj ⊢
      field_simp [hlam2]
      linarith
    have hα_ne : α ≠ 0 := by
      intro hα0
      rw [hα0, zero_smul, zero_add] at ha3_eq
      have hβ_ne : β ≠ 0 := fun hβ0 => ha₃ (by rw [ha3_eq, hβ0, zero_smul])
      exact hnp23 ⟨β, hβ_ne, ha3_eq⟩
    have hβ_ne : β ≠ 0 := by
      intro hβ0
      rw [hβ0, zero_smul, add_zero] at ha3_eq
      exact hnp13 ⟨α, hα_ne, ha3_eq⟩
    let δ : ℚ := c₃ - α * c₁ - β * c₂
    have hdot3 : ∀ x : EuclideanSpace ℝ (Fin 3),
        ratDot a₃ x - (c₃ : ℝ) =
          (α : ℝ) * (ratDot a₁ x - (c₁ : ℝ)) + (β : ℝ) * (ratDot a₂ x - (c₂ : ℝ)) -
            (δ : ℝ) := by
      intro x
      have hdot_lin : ratDot a₃ x = (α : ℝ) * ratDot a₁ x + (β : ℝ) * ratDot a₂ x := by
        rw [ha3_eq, ratDot_eq_sum, ratDot_eq_sum, ratDot_eq_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_add, Rat.cast_mul]
        ring
      rw [hdot_lin]
      dsimp only [δ]
      push_cast
      ring
    have hαR : (α : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hα_ne
    have hβR : (β : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hβ_ne
    -- Convenience: given desired signs `(s₁, s₂, s₃)` for `(u, v, α u + β v - δ)`.
    have hoct_uv : ∀ σ : Fin 3 → Bool,
        octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ ≠ ⊥ ↔
        ∃ u v : ℝ,
          (if σ 0 then 0 < u else u < 0) ∧
          (if σ 1 then 0 < v else v < 0) ∧
          (if σ 2 then (δ : ℝ) < (α : ℝ) * u + (β : ℝ) * v
            else (α : ℝ) * u + (β : ℝ) * v < (δ : ℝ)) := by
      intro σ
      rw [hoct_ne σ]
      constructor
      · rintro ⟨x, h0, h1, h2⟩
        refine ⟨ratDot a₁ x - (c₁ : ℝ), ratDot a₂ x - (c₂ : ℝ), ?_, ?_, ?_⟩
        · cases hσ : σ 0 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at h0 ⊢ <;> linarith
        · cases hσ : σ 1 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at h1 ⊢ <;> linarith
        · have hd := hdot3 x
          cases hσ : σ 2 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at h2 ⊢ <;> linarith
      · rintro ⟨u, v, hu, hv, huv⟩
        obtain ⟨x, hx1, hx2⟩ := ratDot_pair_surjective ha₁ ha₂ hnp12 ((c₁ : ℝ) + u) ((c₂ : ℝ) + v)
        refine ⟨x, ?_, ?_, ?_⟩
        · cases hσ : σ 0 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hu ⊢ <;> linarith
        · cases hσ : σ 1 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at hv ⊢ <;> linarith
        · have hd := hdot3 x
          rw [hx1, hx2, add_sub_cancel_left, add_sub_cancel_left] at hd
          cases hσ : σ 2 <;> simp only [hσ, ↓reduceIte, Bool.false_eq_true] at huv ⊢ <;> linarith
    have hsign_div : ∀ (r : ℚ) (_ : r ≠ 0) (b : Bool),
        (r : ℝ) * (if b then (1 : ℝ) else -1) / |(r : ℝ)| =
          if b = decide (0 < r) then (1 : ℝ) else -1 := by
      intro r hr b
      have hrR : (r : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hr
      rcases lt_or_gt_of_ne hr with hneg | hpos
      · have hnegR : (r : ℝ) < 0 := by exact_mod_cast hneg
        rw [abs_of_neg hnegR]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, not_lt.mpr hneg.le, decide_false]
          field_simp [hrR]
        · simp only [↓reduceIte, not_lt.mpr hneg.le, decide_false, Bool.true_eq_false]
          field_simp [hrR]
      · have hposR : 0 < (r : ℝ) := by exact_mod_cast hpos
        rw [abs_of_pos hposR]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, hpos, decide_true]
          field_simp [hrR]
        · simp only [↓reduceIte, hpos, decide_true]
          field_simp [hrR]
    have hsign_pos_iff : ∀ (r : ℚ) (_ : r ≠ 0) (b : Bool),
        (if b = decide (0 < r) then (1 : ℝ) else -1) = 1 ↔ b = decide (0 < r) := by
      intro r _ b
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h1 => by norm_num at h1, fun h2 => (h h2).elim⟩
    have hsign_neg_iff : ∀ (r : ℚ) (_ : r ≠ 0) (b : Bool),
        (if b = decide (0 < r) then (1 : ℝ) else -1) = -1 ↔ b = decide (r < 0) := by
      intro r hr b
      rcases lt_or_gt_of_ne hr with hlt | hgt
      · cases b <;> simp [hlt, not_lt.mpr hlt.le]; norm_num
      · cases b <;> simp [hgt, not_lt.mpr hgt.le]; norm_num
    by_cases hδ : δ = 0
    · -- Subcase 2a: Fan (`δ = 0`, 2 empty octants, all 3 planes share `frontier y₁ ∩ frontier y₂`)!
      let σ₁ : Fin 3 → Bool := ![decide (0 < α), decide (0 < β), false]
      let σ₂ : Fin 3 → Bool := ![decide (α < 0), decide (β < 0), true]
      have hσ1_0 : σ₁ 0 = decide (0 < α) := rfl
      have hσ1_1 : σ₁ 1 = decide (0 < β) := rfl
      have hσ1_2 : σ₁ 2 = false := rfl
      have hσ2_0 : σ₂ 0 = decide (α < 0) := rfl
      have hσ2_1 : σ₂ 1 = decide (β < 0) := rfl
      have hσ2_2 : σ₂ 2 = true := rfl
      have hσ12 : σ₁ ≠ σ₂ := fun h => by
        have := congrFun h 2; rw [hσ1_2, hσ2_2] at this; exact Bool.false_ne_true this
      have hemp1 : octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ₁ = ⊥ := by
        by_contra hne
        obtain ⟨u, v, hu, hv, huv⟩ := (hoct_uv σ₁).mp hne
        rw [hσ1_0] at hu; rw [hσ1_1] at hv; rw [hσ1_2, hδ, Rat.cast_zero] at huv
        have hau : 0 < (α : ℝ) * u := by
          rcases lt_or_gt_of_ne hα_ne with hneg | hpos
          · simp only [not_lt.mpr hneg.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hu
            exact mul_pos_of_neg_of_neg (by exact_mod_cast hneg) hu
          · simp only [hpos, decide_true, ↓reduceIte] at hu
            exact mul_pos (by exact_mod_cast hpos) hu
        have hbv : 0 < (β : ℝ) * v := by
          rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
          · simp only [not_lt.mpr hneg.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hv
            exact mul_pos_of_neg_of_neg (by exact_mod_cast hneg) hv
          · simp only [hpos, decide_true, ↓reduceIte] at hv
            exact mul_pos (by exact_mod_cast hpos) hv
        simp only [Bool.false_eq_true, ↓reduceIte] at huv
        linarith
      have hemp2 : octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ₂ = ⊥ := by
        by_contra hne
        obtain ⟨u, v, hu, hv, huv⟩ := (hoct_uv σ₂).mp hne
        rw [hσ2_0] at hu; rw [hσ2_1] at hv; rw [hσ2_2, hδ, Rat.cast_zero] at huv
        have hau : (α : ℝ) * u < 0 := by
          rcases lt_or_gt_of_ne hα_ne with hneg | hpos
          · simp only [hneg, decide_true, ↓reduceIte] at hu
            exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hu
          · simp only [not_lt.mpr hpos.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hu
            exact mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hu
        have hbv : (β : ℝ) * v < 0 := by
          rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
          · simp only [hneg, decide_true, ↓reduceIte] at hv
            exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hv
          · simp only [not_lt.mpr hpos.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hv
            exact mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hv
        simp only [↓reduceIte] at huv
        linarith
      have hother_ne : ∀ σ : Fin 3 → Bool, σ ≠ σ₁ → σ ≠ σ₂ →
          octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
            (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ ≠ ⊥ := by
        intro σ hne1 hne2
        rw [hoct_uv σ]
        let s0 : ℝ := if σ 0 then 1 else -1
        let s1 : ℝ := if σ 1 then 1 else -1
        have hαabs : 0 < |(α : ℝ)| := abs_pos.mpr hαR
        have hβabs : 0 < |(β : ℝ)| := abs_pos.mpr hβR
        let sa : ℝ := (α : ℝ) * s0 / |(α : ℝ)|
        let sb : ℝ := (β : ℝ) * s1 / |(β : ℝ)|
        have hsa_eq : sa = if σ 0 = decide (0 < α) then (1 : ℝ) else -1 :=
          hsign_div α hα_ne (σ 0)
        have hsb_eq : sb = if σ 1 = decide (0 < β) then (1 : ℝ) else -1 :=
          hsign_div β hβ_ne (σ 1)
        have hsa_cases : sa = 1 ∨ sa = -1 := by
          rw [hsa_eq]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hsb_cases : sb = 1 ∨ sb = -1 := by
          rw [hsb_eq]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hσ0_iff : sa = 1 ↔ σ 0 = decide (0 < α) := by
          rw [hsa_eq]; exact hsign_pos_iff α hα_ne (σ 0)
        have hσ1_iff : sb = 1 ↔ σ 1 = decide (0 < β) := by
          rw [hsb_eq]; exact hsign_pos_iff β hβ_ne (σ 1)
        have hσ0_neg : sa = -1 ↔ σ 0 = decide (α < 0) := by
          rw [hsa_eq]; exact hsign_neg_iff α hα_ne (σ 0)
        have hσ1_neg : sb = -1 ↔ σ 1 = decide (β < 0) := by
          rw [hsb_eq]; exact hsign_neg_iff β hβ_ne (σ 1)
        have hchoose : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
            (if σ 2 then (0 : ℝ) < sa * p + sb * q else sa * p + sb * q < 0) := by
          rcases hsa_cases with hsa | hsa <;> rcases hsb_cases with hsb | hsb <;> cases h2 : σ 2
          · exfalso; apply hne1; funext i; fin_cases i
            · exact hσ0_iff.mp hsa
            · exact hσ1_iff.mp hsb
            · exact h2
          · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exact ⟨1, 2, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exact ⟨2, 1, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exact ⟨2, 1, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exact ⟨1, 2, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]⟩
          · exfalso; apply hne2; funext i; fin_cases i
            · exact hσ0_neg.mp hsa
            · exact hσ1_neg.mp hsb
            · exact h2
        obtain ⟨p, q, hp, hq, hpq⟩ := hchoose
        refine ⟨s0 * p / |(α : ℝ)|, s1 * q / |(β : ℝ)|, ?_, ?_, ?_⟩
        · cases h0 : σ 0 <;> simp only [h0, ↓reduceIte, Bool.false_eq_true, s0]
          · exact div_neg_of_neg_of_pos (by linarith) hαabs
          · exact div_pos (by linarith) hαabs
        · cases h1 : σ 1 <;> simp only [h1, ↓reduceIte, Bool.false_eq_true, s1]
          · exact div_neg_of_neg_of_pos (by linarith) hβabs
          · exact div_pos (by linarith) hβabs
        · have heq : (α : ℝ) * (s0 * p / |(α : ℝ)|) + (β : ℝ) * (s1 * q / |(β : ℝ)|) =
              sa * p + sb * q := by dsimp [sa, sb]; ring
          rw [heq, hδ, Rat.cast_zero]
          exact hpq
      have hfan : IsFan3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) := ⟨hpw, σ₁, σ₂, hσ12, hemp1, hemp2, hother_ne⟩
      have hsub :
          frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) :
            Set (EuclideanSpace ℝ (Fin 3))) := by
        intro x ⟨hx1, hx2⟩
        rw [hfr1, mem_rationalHyperplane_iff] at hx1
        rw [hfr2, mem_rationalHyperplane_iff] at hx2
        rw [hfr3, mem_rationalHyperplane_iff]
        have hd := hdot3 x
        rw [hx1, hx2, hδ, Rat.cast_zero] at hd
        linarith
      have hnot_cor : ¬ IsCorner3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
          (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) :=
        fun h => h.2 σ₁ hemp1
      have hnot_prism : ¬ IsPrism3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
          (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) := by
        rintro ⟨_, σ₀, _, hun⟩
        by_cases h1 : σ₁ = σ₀
        · exact hun σ₂ (h1 ▸ hσ12.symm) hemp2
        · exact hun σ₁ h1 hemp1
      have hnot_empty :
          frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ≠
            ∅ := by
        obtain ⟨x, hx1, hx2⟩ := ratDot_pair_surjective ha₁ ha₂ hnp12 (c₁ : ℝ) (c₂ : ℝ)
        have h1 : x ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) :=
          hfr1.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx1
        have h2 : x ∈ frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) :=
          hfr2.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx2
        exact Set.nonempty_iff_ne_empty.mp ⟨x, ⟨h1, h2⟩, hsub ⟨h1, h2⟩⟩
      have hnot_uniq : ¬ ∃! p : EuclideanSpace ℝ (Fin 3),
          p ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) := by
        rintro ⟨p, hp, hp_uniq⟩
        obtain ⟨w, hw_ne, hw1, hw2⟩ := cross_product_orth_ne_zero ha₁ ha₂ hnp12
        have hp'1 :
            p + ratPoint w ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) := by
          rw [hfr1, mem_rationalHyperplane_iff, ratDot_add, ratDot_ratPoint, hw1, Rat.cast_zero,
            add_zero]
          exact (mem_rationalHyperplane_iff _ _ _).mp (hfr1 ▸ hp.1.1)
        have hp'2 :
            p + ratPoint w ∈ frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) := by
          rw [hfr2, mem_rationalHyperplane_iff, ratDot_add, ratDot_ratPoint, hw2, Rat.cast_zero,
            add_zero]
          exact (mem_rationalHyperplane_iff _ _ _).mp (hfr2 ▸ hp.1.2)
        have hp'_eq : p + ratPoint w = p :=
          hp_uniq (p + ratPoint w) ⟨⟨hp'1, hp'2⟩, hsub ⟨hp'1, hp'2⟩⟩
        have hw0 : ratPoint w = 0 := by
          have : p + ratPoint w = p + 0 := by simpa using hp'_eq
          exact add_left_cancel this
        apply hw_ne; funext i
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z i) hw0
        simp only [ratPoint_apply, PiLp.zero_apply] at this
        exact_mod_cast this
      exact ⟨⟨fun h => (hnot_cor h).elim, fun h => (hnot_uniq h).elim⟩,
        ⟨fun h => (hnot_prism h).elim, fun h => (hnot_empty h).elim⟩,
        ⟨fun _ => hsub, fun _ => hfan⟩, Or.inr (Or.inr hfan)⟩
    · -- Subcase 2b: Prism (`δ ≠ 0`, 1 empty octant, empty triple intersection)!
      let σ₀ : Fin 3 → Bool :=
        if 0 < δ then ![decide (α < 0), decide (β < 0), true]
        else ![decide (0 < α), decide (0 < β), false]
      have hemp0 : octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ₀ = ⊥ := by
        by_contra hne
        obtain ⟨u, v, hu, hv, huv⟩ := (hoct_uv σ₀).mp hne
        rcases lt_or_gt_of_ne hδ with hδneg | hδpos
        · have hnot : ¬ (0 < δ) := not_lt.mpr hδneg.le
          have hδR : (δ : ℝ) < 0 := by exact_mod_cast hδneg
          have hσ0_0 : σ₀ 0 = decide (0 < α) := by simp [σ₀, hnot]
          have hσ0_1 : σ₀ 1 = decide (0 < β) := by simp [σ₀, hnot]
          have hσ0_2 : σ₀ 2 = false := by simp [σ₀, hnot]
          rw [hσ0_0] at hu; rw [hσ0_1] at hv; rw [hσ0_2] at huv
          have hau : 0 < (α : ℝ) * u := by
            rcases lt_or_gt_of_ne hα_ne with hneg | hpos
            · simp only [not_lt.mpr hneg.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hu
              exact mul_pos_of_neg_of_neg (by exact_mod_cast hneg) hu
            · simp only [hpos, decide_true, ↓reduceIte] at hu
              exact mul_pos (by exact_mod_cast hpos) hu
          have hbv : 0 < (β : ℝ) * v := by
            rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
            · simp only [not_lt.mpr hneg.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hv
              exact mul_pos_of_neg_of_neg (by exact_mod_cast hneg) hv
            · simp only [hpos, decide_true, ↓reduceIte] at hv
              exact mul_pos (by exact_mod_cast hpos) hv
          simp only [Bool.false_eq_true, ↓reduceIte] at huv
          linarith
        · have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
          have hσ0_0 : σ₀ 0 = decide (α < 0) := by simp [σ₀, hδpos]
          have hσ0_1 : σ₀ 1 = decide (β < 0) := by simp [σ₀, hδpos]
          have hσ0_2 : σ₀ 2 = true := by simp [σ₀, hδpos]
          rw [hσ0_0] at hu; rw [hσ0_1] at hv; rw [hσ0_2] at huv
          have hau : (α : ℝ) * u < 0 := by
            rcases lt_or_gt_of_ne hα_ne with hneg | hpos
            · simp only [hneg, decide_true, ↓reduceIte] at hu
              exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hu
            · simp only [not_lt.mpr hpos.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hu
              exact mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hu
          have hbv : (β : ℝ) * v < 0 := by
            rcases lt_or_gt_of_ne hβ_ne with hneg | hpos
            · simp only [hneg, decide_true, ↓reduceIte] at hv
              exact mul_neg_of_neg_of_pos (by exact_mod_cast hneg) hv
            · simp only [not_lt.mpr hpos.le, decide_false, Bool.false_eq_true, ↓reduceIte] at hv
              exact mul_neg_of_pos_of_neg (by exact_mod_cast hpos) hv
          simp only [↓reduceIte] at huv
          linarith
      have hother_ne : ∀ σ ≠ σ₀,
          octant3 (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
            (ROQ.rationalHalfSpace a₃ ha₃ c₃) σ ≠ ⊥ := by
        intro σ hne
        rw [hoct_uv σ]
        let s0 : ℝ := if σ 0 then 1 else -1
        let s1 : ℝ := if σ 1 then 1 else -1
        have hαabs : 0 < |(α : ℝ)| := abs_pos.mpr hαR
        have hβabs : 0 < |(β : ℝ)| := abs_pos.mpr hβR
        let sa : ℝ := (α : ℝ) * s0 / |(α : ℝ)|
        let sb : ℝ := (β : ℝ) * s1 / |(β : ℝ)|
        have hsa_eq : sa = if σ 0 = decide (0 < α) then (1 : ℝ) else -1 :=
          hsign_div α hα_ne (σ 0)
        have hsb_eq : sb = if σ 1 = decide (0 < β) then (1 : ℝ) else -1 :=
          hsign_div β hβ_ne (σ 1)
        have hsa_cases : sa = 1 ∨ sa = -1 := by
          rw [hsa_eq]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hsb_cases : sb = 1 ∨ sb = -1 := by
          rw [hsb_eq]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
        have hσ0_pos : sa = 1 ↔ σ 0 = decide (0 < α) := by
          rw [hsa_eq]; exact hsign_pos_iff α hα_ne (σ 0)
        have hσ1_pos : sb = 1 ↔ σ 1 = decide (0 < β) := by
          rw [hsb_eq]; exact hsign_pos_iff β hβ_ne (σ 1)
        have hσ0_neg : sa = -1 ↔ σ 0 = decide (α < 0) := by
          rw [hsa_eq]; exact hsign_neg_iff α hα_ne (σ 0)
        have hσ1_neg : sb = -1 ↔ σ 1 = decide (β < 0) := by
          rw [hsb_eq]; exact hsign_neg_iff β hβ_ne (σ 1)
        have hchoose : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧
            (if σ 2 then (δ : ℝ) < sa * p + sb * q else sa * p + sb * q < (δ : ℝ)) := by
          rcases lt_or_gt_of_ne hδ with hδneg | hδpos
          · have hδR : (δ : ℝ) < 0 := by exact_mod_cast hδneg
            have hnot : ¬ (0 < δ) := not_lt.mpr hδneg.le
            rcases hsa_cases with hsa | hsa <;> rcases hsb_cases with hsb | hsb <;> cases h2 : σ 2
            · exfalso; apply hne; funext i; fin_cases i
              · simpa [σ₀, hnot] using hσ0_pos.mp hsa
              · simpa [σ₀, hnot] using hσ1_pos.mp hsb
              · simpa [σ₀, hnot] using h2
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, -(δ : ℝ) + 2, by norm_num, by linarith, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨-(δ : ℝ) + 2, 1, by linarith, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨-(δ : ℝ) + 1, 1, by linarith, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨-(δ : ℝ) / 4, -(δ : ℝ) / 4, by linarith, by linarith,
                by simp [hsa, hsb]; linarith⟩
          · have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδpos
            rcases hsa_cases with hsa | hsa <;> rcases hsb_cases with hsb | hsb <;> cases h2 : σ 2
            · exact ⟨(δ : ℝ) / 4, (δ : ℝ) / 4, by linarith, by linarith,
                by simp [hsa, hsb]; linarith⟩
            · exact ⟨(δ : ℝ) + 1, 1, by linarith, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨(δ : ℝ) + 2, 1, by linarith, by norm_num, by simp [hsa, hsb]⟩
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, (δ : ℝ) + 2, by norm_num, by linarith, by simp [hsa, hsb]; linarith⟩
            · exact ⟨1, 1, by norm_num, by norm_num, by simp [hsa, hsb]; linarith⟩
            · exfalso; apply hne; funext i; fin_cases i
              · simpa [σ₀, hδpos] using hσ0_neg.mp hsa
              · simpa [σ₀, hδpos] using hσ1_neg.mp hsb
              · simpa [σ₀, hδpos] using h2
        obtain ⟨p, q, hp, hq, hpq⟩ := hchoose
        refine ⟨s0 * p / |(α : ℝ)|, s1 * q / |(β : ℝ)|, ?_, ?_, ?_⟩
        · cases h0 : σ 0 <;> simp only [h0, ↓reduceIte, Bool.false_eq_true, s0]
          · exact div_neg_of_neg_of_pos (by linarith) hαabs
          · exact div_pos (by linarith) hαabs
        · cases h1 : σ 1 <;> simp only [h1, ↓reduceIte, Bool.false_eq_true, s1]
          · exact div_neg_of_neg_of_pos (by linarith) hβabs
          · exact div_pos (by linarith) hβabs
        · have heq : (α : ℝ) * (s0 * p / |(α : ℝ)|) + (β : ℝ) * (s1 * q / |(β : ℝ)|) =
              sa * p + sb * q := by dsimp [sa, sb]; ring
          rw [heq]; exact hpq
      have hprism : IsPrism3D (ROQ.rationalHalfSpace a₁ ha₁ c₁) (ROQ.rationalHalfSpace a₂ ha₂ c₂)
          (ROQ.rationalHalfSpace a₃ ha₃ c₃) := ⟨hpw, σ₀, hemp0, hother_ne⟩
      have hempty :
          frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
          frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) =
            ∅ := by
        ext x
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
        rintro ⟨⟨hx1, hx2⟩, hx3⟩
        rw [hfr1, mem_rationalHyperplane_iff] at hx1
        rw [hfr2, mem_rationalHyperplane_iff] at hx2
        rw [hfr3, mem_rationalHyperplane_iff] at hx3
        have hd := hdot3 x
        rw [hx1, hx2, hx3] at hd
        simp only [sub_self, mul_zero, add_zero, zero_sub] at hd
        have hδR : (δ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hδ
        exact hδR (by linarith)
      have hnot_cor : ¬ IsCorner3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
          (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) :=
        fun h => h.2 σ₀ hemp0
      have hnot_fan : ¬ IsFan3D (ROQ.rationalHalfSpace a₁ ha₁ c₁)
          (ROQ.rationalHalfSpace a₂ ha₂ c₂) (ROQ.rationalHalfSpace a₃ ha₃ c₃) := by
        rintro ⟨_, σ₁, σ₂, h12, h1, h2, _⟩
        by_cases heq1 : σ₁ = σ₀
        · exact hother_ne σ₂ (heq1 ▸ h12.symm) h2
        · exact hother_ne σ₁ heq1 h1
      have hnot_uniq : ¬ ∃! p : EuclideanSpace ℝ (Fin 3),
          p ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) := by
        rintro ⟨p, hp, _⟩; rw [hempty] at hp; exact hp
      have hnot_sub :
          ¬ (frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ∩
            frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
            frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) :
              Set (EuclideanSpace ℝ (Fin 3)))) := by
        intro hsub
        obtain ⟨x, hx1, hx2⟩ := ratDot_pair_surjective ha₁ ha₂ hnp12 (c₁ : ℝ) (c₂ : ℝ)
        have h1 : x ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) :=
          hfr1.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx1
        have h2 : x ∈ frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) :=
          hfr2.symm ▸ (mem_rationalHyperplane_iff _ _ _).mpr hx2
        have hmem : x ∈ frontier ((ROQ.rationalHalfSpace a₁ ha₁ c₁ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₂ ha₂ c₂ : ROQ 3) : Set _) ∩
            frontier ((ROQ.rationalHalfSpace a₃ ha₃ c₃ : ROQ 3) : Set _) :=
          ⟨⟨h1, h2⟩, hsub ⟨h1, h2⟩⟩
        rw [hempty] at hmem; exact hmem
      exact ⟨⟨fun h => (hnot_cor h).elim, fun h => (hnot_uniq h).elim⟩,
        ⟨fun _ => hempty, fun _ => hprism⟩,
        ⟨fun h => (hnot_fan h).elim, fun h => (hnot_sub h).elim⟩, Or.inr (Or.inl hprism)⟩

/-- Three-dimensional oriented coordinate frame (`frame`, `main.tex:358-360`, repaired to an
oriented rational tetrahedron). -/
def IsFrame3D (f : Fin 4 → ROQ 3) : Prop :=
  IsOrientedSimplex f

/-- Characterization of `IsFrame3D` as `IsOrientedSimplex`. -/
theorem isFrame3D_iff (f : Fin 4 → ROQ 3) : IsFrame3D f ↔ IsOrientedSimplex f := by
  rfl

/-- First-order definability of `IsFrame3D` in `M³`. -/
theorem spatialDef_isFrame3D {α : Type*} (idx : Fin 4 → α) :
    SpatialDef 3 (fun v : α → ROQ 3 => IsFrame3D (fun i => v (idx i))) :=
  spatialDef_isOrientedSimplex (n := 3) idx

/-- The standard 3D frame `stdFrame3` satisfies `IsFrame3D`. -/
theorem isFrame3D_stdFrame3 : IsFrame3D stdFrame3 :=
  isOrientedSimplex_stdFrame3

/-- Left rational half-space projection from `IsLine3D`. -/
theorem isLine3D_left_hs {y₁ y₂ : ROQ 3} (h : IsLine3D y₁ y₂) : ROQ.IsRationalHalfSpace y₁ :=
  ((isIntersectingHalfSpaces_iff y₁ y₂).mp h).1

/-- Right rational half-space projection from `IsLine3D`. -/
theorem isLine3D_right_hs {y₁ y₂ : ROQ 3} (h : IsLine3D y₁ y₂) : ROQ.IsRationalHalfSpace y₂ :=
  ((isIntersectingHalfSpaces_iff y₁ y₂).mp h).2.1

/-- First rational half-space projection from `IsCorner3D`. -/
theorem isCorner3D_first_hs {y₁ y₂ y₃ : ROQ 3} (h : IsCorner3D y₁ y₂ y₃) :
    ROQ.IsRationalHalfSpace y₁ :=
  isLine3D_left_hs h.1.1

/-- Defining characterization of `PairwiseLines3D`. -/
theorem pairwiseLines3D_iff (y₁ y₂ y₃ : ROQ 3) :
    PairwiseLines3D y₁ y₂ y₃ ↔ IsLine3D y₁ y₂ ∧ IsLine3D y₁ y₃ ∧ IsLine3D y₂ y₃ := by
  rfl

/-- Two half-spaces meeting in a line are distinct. -/
theorem isLine3D_ne {y₁ y₂ : ROQ 3} (h : IsLine3D y₁ y₂) : y₁ ≠ y₂ := by
  have h' := (isIntersectingHalfSpaces_iff y₁ y₂).mp h
  intro heq
  exact h'.2.2.2.1 (by rw [heq, inf_compl_eq_bot])

/-- Two half-spaces meeting in a line are not complementary. -/
theorem isLine3D_ne_compl {y₁ y₂ : ROQ 3} (h : IsLine3D y₁ y₂) : y₁ ≠ y₂ᶜ := by
  have h' := (isIntersectingHalfSpaces_iff y₁ y₂).mp h
  intro heq
  exact h'.2.2.1 (by rw [heq, compl_inf_eq_bot])

/-- `IsLine3D` is symmetric. -/
theorem isLine3D_symm {y₁ y₂ : ROQ 3} (h : IsLine3D y₁ y₂) : IsLine3D y₂ y₁ := by
  obtain ⟨a₁, ha₁, c₁, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_left_hs h)
  obtain ⟨a₂, ha₂, c₂, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp (isLine3D_right_hs h)
  rw [isLine3D_iff ha₂ ha₁ c₂ c₁]
  rintro ⟨q, hq, hqa⟩
  apply (isLine3D_iff ha₁ ha₂ c₁ c₂).mp h
  exact ⟨q⁻¹, inv_ne_zero hq, by rw [hqa, inv_smul_smul₀ hq]⟩

/-- A prism configuration satisfies `PairwiseLines3D`. -/
theorem isPrism3D_pairwiseLines {y₁ y₂ y₃ : ROQ 3} (h : IsPrism3D y₁ y₂ y₃) :
    PairwiseLines3D y₁ y₂ y₃ :=
  h.1

/-- A fan configuration satisfies `PairwiseLines3D`. -/
theorem isFan3D_pairwiseLines {y₁ y₂ y₃ : ROQ 3} (h : IsFan3D y₁ y₂ y₃) :
    PairwiseLines3D y₁ y₂ y₃ :=
  h.1

/-- Swapping the last two arguments preserves `IsFan3D`. -/
theorem isFan3D_swap23 {y₁ y₂ y₃ : ROQ 3} (h : IsFan3D y₁ y₂ y₃) :
    IsFan3D y₁ y₃ y₂ := by
  obtain ⟨⟨h12, h13, h23⟩, σ₁, σ₂, hne12, h1, h2, hall⟩ := h
  have hswap : ∀ σ : Fin 3 → Bool,
      octant3 y₁ y₃ y₂ σ = octant3 y₁ y₂ y₃ ![σ 0, σ 2, σ 1] := by
    intro σ
    apply SetLike.coe_injective
    simp only [octant3, ROQ.coe_finset_inf]
    ext p
    simp only [mem_iInter, Finset.mem_univ, forall_const]
    constructor <;> intro h k <;> fin_cases k
    · exact h 0
    · exact h 2
    · exact h 1
    · exact h 0
    · exact h 2
    · exact h 1
  refine ⟨⟨h13, h12, isLine3D_symm h23⟩, ![σ₁ 0, σ₁ 2, σ₁ 1], ![σ₂ 0, σ₂ 2, σ₂ 1],
    ?_, ?_, ?_, ?_⟩
  · intro heq; apply hne12; funext i; fin_cases i
    · exact congrFun heq 0
    · exact congrFun heq 2
    · exact congrFun heq 1
  · rw [hswap]; convert h1; funext i; fin_cases i <;> rfl
  · rw [hswap]; convert h2; funext i; fin_cases i <;> rfl
  · intro σ hne1 hne2
    rw [hswap]
    apply hall ![σ 0, σ 2, σ 1]
    · intro h0; apply hne1; funext i; fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 2
      · exact congrFun h0 1
    · intro h0; apply hne2; funext i; fin_cases i
      · exact congrFun h0 0
      · exact congrFun h0 2
      · exact congrFun h0 1

/-- Cyclic permutation of arguments preserves `IsFan3D`. -/
theorem isFan3D_cycle {y₁ y₂ y₃ : ROQ 3} (h : IsFan3D y₁ y₂ y₃) :
    IsFan3D y₂ y₃ y₁ := by
  obtain ⟨⟨h12, h13, h23⟩, σ₁, σ₂, hne12, h1, h2, hall⟩ := h
  have hswap : ∀ σ : Fin 3 → Bool,
      octant3 y₂ y₃ y₁ σ = octant3 y₁ y₂ y₃ ![σ 2, σ 0, σ 1] := by
    intro σ
    apply SetLike.coe_injective
    simp only [octant3, ROQ.coe_finset_inf]
    ext p
    simp only [mem_iInter, Finset.mem_univ, forall_const]
    constructor <;> intro h k <;> fin_cases k
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 1
    · exact h 2
    · exact h 0
  refine ⟨⟨h23, isLine3D_symm h12, isLine3D_symm h13⟩,
    ![σ₁ 1, σ₁ 2, σ₁ 0], ![σ₂ 1, σ₂ 2, σ₂ 0], ?_, ?_, ?_, ?_⟩
  · intro heq; apply hne12; funext i; fin_cases i
    · exact congrFun heq 2
    · exact congrFun heq 0
    · exact congrFun heq 1
  · rw [hswap]; convert h1; funext i; fin_cases i <;> rfl
  · rw [hswap]; convert h2; funext i; fin_cases i <;> rfl
  · intro σ hne1 hne2
    rw [hswap]
    apply hall ![σ 2, σ 0, σ 1]
    · intro h0; apply hne1; funext i; fin_cases i
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact congrFun h0 0
    · intro h0; apply hne2; funext i; fin_cases i
      · exact congrFun h0 1
      · exact congrFun h0 2
      · exact congrFun h0 0

/-- Counterexample documenting `main.tex:359-360`:
(1) The tuple `({x > 0}, {y > 0}, {z > 0}, {x + y + z > 0})` satisfies the paper's literal formula
`corner(y₁, y₂, y₃) ∧ line(y₁, y') ∧ line(y₂, y') ∧ line(y₃, y')`, yet all four planes pass
through the origin `0`, so `y'` does not determine distinct unit points on the axes and does not
form a valid coordinate frame (`¬ IsFrame3D`).
(2) Even for the intended standard tetrahedron `stdFrame3`, `(f 0, f 1, f 3)` forms a corner
(`IsCorner3D`) rather than a prism (`¬ IsPrism3D`), correcting the prose at `main.tex:360`. -/
theorem paper_frame_formula_counterexample :
    let y₁ := stdFrame3 0
    let y₂ := stdFrame3 1
    let y₃ := stdFrame3 2
    let yOrigin := ROQ.rationalHalfSpace ![1, 1, 1]
      (by intro h; have := congrFun h 0; simp at this) 0
    (IsCorner3D y₁ y₂ y₃ ∧ IsLine3D y₁ yOrigin ∧ IsLine3D y₂ yOrigin ∧ IsLine3D y₃ yOrigin ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈
        frontier (y₁ : Set _) ∩ frontier (y₂ : Set _) ∩
          frontier (y₃ : Set _) ∩ frontier (yOrigin : Set _) ∧
      ¬ IsFrame3D ![y₁, y₂, y₃, yOrigin]) ∧
    (IsCorner3D (stdFrame3 0) (stdFrame3 1) (stdFrame3 3) ∧
      ¬ IsPrism3D (stdFrame3 0) (stdFrame3 1) (stdFrame3 3)) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hneO : (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  let yO : ROQ 3 := ROQ.rationalHalfSpace ![1, 1, 1] hneO 0
  have hstd := (isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3
  have hcor123 : IsCorner3D (stdFrame3 0) (stdFrame3 1) (stdFrame3 2) := by
    rw [isCorner3D_iff_isNCorner]
    have h := hstd.2.1 3
    have hfn : (fun j : Fin 3 => stdFrame3 ((3 : Fin 4).succAbove j)) =
        ![stdFrame3 0, stdFrame3 1, stdFrame3 2] := by
      funext j; fin_cases j <;> rfl
    rwa [hfn] at h
  have hcor013 : IsCorner3D (stdFrame3 0) (stdFrame3 1) (stdFrame3 3) := by
    rw [isCorner3D_iff_isNCorner]
    have h := hstd.2.1 2
    have hfn : (fun j : Fin 3 => stdFrame3 ((2 : Fin 4).succAbove j)) =
        ![stdFrame3 0, stdFrame3 1, stdFrame3 3] := by
      funext j; fin_cases j <;> rfl
    rwa [hfn] at h
  refine ⟨⟨hcor123, ?_, ?_, ?_, ?_, ?_⟩, hcor013, ?_⟩
  · rw [stdFrame3_zero, isLine3D_iff hne0 hneO 0 0]
    rintro ⟨q, _, hq⟩
    have := congrFun hq 1; simp at this
  · rw [stdFrame3_one, isLine3D_iff hne1 hneO 0 0]
    rintro ⟨q, _, hq⟩
    have := congrFun hq 0; simp at this
  · rw [stdFrame3_two, isLine3D_iff hne2 hneO 0 0]
    rintro ⟨q, _, hq⟩
    have := congrFun hq 0; simp at this
  · refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [stdFrame3_zero, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne0 0,
        mem_rationalHyperplane_iff, ratDot_zero, Rat.cast_zero]
    · rw [stdFrame3_one, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne1 0,
        mem_rationalHyperplane_iff, ratDot_zero, Rat.cast_zero]
    · rw [stdFrame3_two, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne2 0,
        mem_rationalHyperplane_iff, ratDot_zero, Rat.cast_zero]
    · rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hneO 0,
        mem_rationalHyperplane_iff, ratDot_zero, Rat.cast_zero]
  · intro hf
    have hne := ((isOrientedSimplex_iff _).mp hf).2.2.2
    have hmem : (ratPoint ![-1, -1, -1]) ∈
        ((Finset.univ.inf fun i : Fin 4 => (![stdFrame3 0, stdFrame3 1, stdFrame3 2, yO] i)ᶜ :
          ROQ 3) : Set _) := by
      rw [ROQ.coe_finset_inf]
      refine mem_iInter₂.mpr fun i _ => ?_
      fin_cases i
      · change ratPoint ![-1, -1, -1] ∈ (((stdFrame3 0)ᶜ : ROQ 3) : Set _)
        rw [stdFrame3_zero, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot3_apply]
        simp
      · change ratPoint ![-1, -1, -1] ∈ (((stdFrame3 1)ᶜ : ROQ 3) : Set _)
        rw [stdFrame3_one, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot3_apply]
        simp
      · change ratPoint ![-1, -1, -1] ∈ (((stdFrame3 2)ᶜ : ROQ 3) : Set _)
        rw [stdFrame3_two, ROQ.rationalHalfSpace_compl,
          ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot3_apply]
        simp
      · change ratPoint ![-1, -1, -1] ∈ ((yOᶜ : ROQ 3) : Set _)
        rw [ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
          mem_rationalHalfSpaceSet_iff, ratDot3_apply]
        norm_num
    rw [hne, ROQ.coe_bot] at hmem
    exact hmem
  · rintro ⟨_, σ₀, h0, _⟩
    exact hcor013.2 σ₀ h0

/-- Counterexamples clarifying the literal quantifier and connective typos in `corner` and `fan`
(`main.tex:332-355`) on the intended 3D fan `(stdFrame3 0, stdFrame3 1, {x + y > 0})`:
(1) `IsFan3D y₁ y₂ yF` and `¬ IsCorner3D y₁ y₂ yF`, yet the literal `main.tex:332` quantifier
prefix `¬∃ x, ¬∃ y, ¬∃ z, ...` (equivalent to `∀ x, ∃ y, ∀ z, ¬...`) holds (witnessed by `y = ⊥`).
(2) Replacing `∧` by `∨` in the uniqueness guard of `fan` (`main.tex:354`) makes the formula
unsatisfiable even on this genuine 3D fan. -/
theorem literal_corner_fan_typo_counterexamples :
    let y₁ := stdFrame3 0
    let y₂ := stdFrame3 1
    let yF := ROQ.rationalHalfSpace ![1, 1, 0]
      (fun h => by have := congrFun h 0; simp at this) 0
    IsFan3D y₁ y₂ yF ∧ ¬ IsCorner3D y₁ y₂ yF ∧
    (¬ ∃ x : ROQ 3, ¬ ∃ y : ROQ 3, ¬ ∃ z : ROQ 3,
      ((x = y₁ ∨ x = y₁ᶜ) ∧ (y = y₂ ∨ y = y₂ᶜ) ∧ (z = yF ∨ z = yFᶜ)) ∧ x ⊓ y ⊓ z = ⊥) ∧
    (¬ ∃ x y z x' y' z' : ROQ 3,
      (((x = y₁ ∨ x = y₁ᶜ) ∧ (y = y₂ ∨ y = y₂ᶜ) ∧ (z = yF ∨ z = yFᶜ)) ∧ x ⊓ y ⊓ z = ⊥) ∧
      (((x' = y₁ ∨ x' = y₁ᶜ) ∧ (y' = y₂ ∨ y' = y₂ᶜ) ∧ (z' = yF ∨ z' = yFᶜ)) ∧ x' ⊓ y' ⊓ z' = ⊥) ∧
      (x ≠ x' ∨ y ≠ y' ∨ z ≠ z') ∧
      ¬ ∃ x'' y'' z'' : ROQ 3,
        ((x'' = y₁ ∨ x'' = y₁ᶜ) ∧ (y'' = y₂ ∨ y'' = y₂ᶜ) ∧ (z'' = yF ∨ z'' = yFᶜ)) ∧
        ((x ≠ x'' ∨ y ≠ y'' ∨ z ≠ z'') ∨ (x' ≠ x'' ∨ y' ≠ y'' ∨ z' ≠ z'')) ∧
        x'' ⊓ y'' ⊓ z'' = ⊥) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hneF : (![1, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  let yF : ROQ 3 := ROQ.rationalHalfSpace ![1, 1, 0] hneF 0
  have hpw : PairwiseLines3D (stdFrame3 0) (stdFrame3 1) yF := by
    refine ⟨?_, ?_, ?_⟩
    · rw [stdFrame3_zero, stdFrame3_one, isLine3D_iff hne0 hne1 0 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 1; simp at this
    · rw [stdFrame3_zero, isLine3D_iff hne0 hneF 0 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 1; simp at this
    · rw [stdFrame3_one, isLine3D_iff hne1 hneF 0 0]
      rintro ⟨q, _, hq⟩; have := congrFun hq 0; simp at this
  have hfan : IsFan3D (stdFrame3 0) (stdFrame3 1) yF := by
    refine (three_planes_classification hpw).2.2.1.mpr fun x ⟨hx1, hx2⟩ => ?_
    rw [stdFrame3_zero, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne0 0,
      mem_rationalHyperplane_iff, ratDot3_apply] at hx1
    rw [stdFrame3_one, ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hne1 0,
      mem_rationalHyperplane_iff, ratDot3_apply] at hx2
    rw [ROQ.coe_rationalHalfSpace, frontier_rationalHalfSpaceSet hneF 0,
      mem_rationalHyperplane_iff, ratDot3_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Rat.cast_zero, Rat.cast_one, one_mul, zero_mul, add_zero, zero_add]
      at hx1 hx2 ⊢
    linarith
  have hnot_cor : ¬ IsCorner3D (stdFrame3 0) (stdFrame3 1) yF := by
    obtain ⟨_, σ₁, _, _, hemp, _, _⟩ := hfan
    exact fun hcor => hcor.2 σ₁ hemp
  refine ⟨hfan, hnot_cor, ?_, ?_⟩
  · rintro ⟨_, hx⟩
    apply hx
    refine ⟨⊥, ?_⟩
    rintro ⟨_, ⟨_, hbot | hbot, _⟩, _⟩
    · exact ROQ.isRationalHalfSpace_ne_bot
        (((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 1) hbot.symm
    · have htop : stdFrame3 1 = ⊤ := by
        simpa [compl_bot] using congrArg compl hbot.symm
      exact ROQ.isRationalHalfSpace_ne_top
        (((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 1) htop
  · rintro ⟨x, y, z, x', y', z', ⟨hxyz, hemp⟩, _, hne, hnone⟩
    refine hnone ⟨x, y, z, hxyz, Or.inr ?_, hemp⟩
    rcases hne with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)

end Basic3D

end Papers.arxiv_2603_16308
