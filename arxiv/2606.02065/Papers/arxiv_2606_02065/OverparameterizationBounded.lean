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

/-! # Bounded-Domain Overparameterization Counterexample and Repaired Characterization

Formalization of Remark 3 (`main.tex:328–330`) of `arXiv:2606.02065v1`, including:
- `RestrictedFacetAdj` and `RestrictedRidgeAdj` encoding interior facet and ridge connectivity,
- `bounded_domain_overparameterization_counterexample`: refutation of the bare bounded-domain
  statement on `A = [0, 4] × [-1, 1]` with disconnected 3-site configurations,
- `bounded_domain_overparameterization_repaired`: full characterization on bounded domains under
  explicit interior facet and vertex-star ridge connectivity.

## Main declarations
- `RestrictedFacetAdj`, `restrictedFacetAdj_def`, `restrictedFacetAdj_iff`,
  `restrictedFacetAdj_symm`
- `RestrictedRidgeAdj`, `restrictedRidgeAdj_def`, `restrictedRidgeAdj_iff`
- `bounded_domain_overparameterization_counterexample`,
  `bounded_domain_overparameterization_repaired`

## Source correspondence
`main.tex` (`arXiv:2606.02065v1`), Section 3 (`main.tex:328–330`,
Remark 3). -/

public section
noncomputable section

open scoped Pointwise RealInnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2606_02065

section RemarkThreeBoundedDomain

private lemma plane_norm_sq {x : EuclideanSpace ℝ (Fin 2)} :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Restricted 2-site facet adjacency inside a domain `A`: distinct sites `a ≠ b` in `φ` share
a point `y ∈ interior A` lying in `laguerreCell φ a ∩ laguerreCell φ b` with strictly smaller
power than all other sites `q ∈ φ \ {a, b}`. -/
def RestrictedFacetAdj {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a b : φ) : Prop :=
  a ≠ b ∧ ∃ y ∈ interior A,
    y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
      ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
        Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q

/-- Definitional equality for `RestrictedFacetAdj`. -/
lemma restrictedFacetAdj_def {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a b : φ) :
    RestrictedFacetAdj φ A a b =
      (a ≠ b ∧ ∃ y ∈ interior A,
        y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
          ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
            Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q) := by rfl

/-- Equivalence characterization for `RestrictedFacetAdj`. -/
lemma restrictedFacetAdj_iff {d : ℕ} {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a b : φ} :
    RestrictedFacetAdj φ A a b ↔
      (a ≠ b ∧ ∃ y ∈ interior A,
        y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
          ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 →
            Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q) := by rfl

/-- Symmetry of `RestrictedFacetAdj`. -/
lemma restrictedFacetAdj_symm {d : ℕ} {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a b : φ}
    (h : RestrictedFacetAdj φ A a b) : RestrictedFacetAdj φ A b a := by
  refine ⟨h.1.symm, ?_⟩
  obtain ⟨y, hyA, hya, hyb, hyq⟩ := h.2
  refine ⟨y, hyA, hyb, hya, fun q hqφ hqb hqa ↦ ?_⟩
  have heq : Metric.laguerreWeightPower y b.1 = Metric.laguerreWeightPower y a.1 :=
    le_antisymm (hyb a.1 a.2) (hya b.1 b.2)
  exact heq ▸ hyq q hqφ hqa hqb

/-- Restricted 3-site ridge link around a vertex `a` inside `A`: distinct neighbors `b ≠ c` of
`a` share with `a` a point `y ∈ interior A` lying in all three cells and strictly closer in power
than all remaining sites `q ∈ φ \ {a, b, c}`. -/
def RestrictedRidgeAdj {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a b c : φ) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ y ∈ interior A,
    y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
      y ∈ Metric.laguerreCell φ c.1 ∧
      ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 → q ≠ c.1 →
        Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q

/-- Definitional equality for `RestrictedRidgeAdj`. -/
lemma restrictedRidgeAdj_def {d : ℕ} (φ : Set (EuclideanSpace ℝ (Fin d) × ℝ))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a b c : φ) :
    RestrictedRidgeAdj φ A a b c =
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ y ∈ interior A,
        y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
          y ∈ Metric.laguerreCell φ c.1 ∧
          ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 → q ≠ c.1 →
            Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q) := by rfl

/-- Equivalence characterization for `RestrictedRidgeAdj`. -/
lemma restrictedRidgeAdj_iff {d : ℕ} {φ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a b c : φ} :
    RestrictedRidgeAdj φ A a b c ↔
      (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∃ y ∈ interior A,
        y ∈ Metric.laguerreCell φ a.1 ∧ y ∈ Metric.laguerreCell φ b.1 ∧
          y ∈ Metric.laguerreCell φ c.1 ∧
          ∀ q ∈ φ, q ≠ a.1 → q ≠ b.1 → q ≠ c.1 →
            Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q) := by rfl

/-- Bounded-domain counterexample to the bare Remark 3 claim (`main.tex:328–330`): on the box
`A = [0, 4] × [-1, 1]`, two 3-site general-position configurations `φ` and `ψ` induce identical
restricted Laguerre cells with nonempty interiors in `A`, yet `ψ` cannot equal
`Metric.laguerreTransform lam c z '' φ` for any `lam > 0`, `c`, `z`. -/
theorem bounded_domain_overparameterization_counterexample :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | y 0 ∈ Set.Icc (0 : ℝ) 4 ∧ y 1 ∈ Set.Icc (-1 : ℝ) 1}
    let p₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 0], 0)
    let p₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[2, 1 / 100], 0)
    let p₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[4, 0], 0)
    let q₂ : EuclideanSpace ℝ (Fin 2) × ℝ :=
      (!₂[6, -1 / 100], -2 * ‖(!₂[4, 0] : EuclideanSpace ℝ (Fin 2)) - !₂[2, 1 / 100]‖ ^ 2)
    let φ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p₀, p₁, p₂}
    let ψ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {p₀, p₁, q₂}
    φ.Finite ∧ ψ.Finite ∧ φ.ncard = ψ.ncard ∧
      IsGeneralPositionSiteSet 2 φ ∧
      (∀ p ∈ φ, (interior (Metric.laguerreCell φ p ∩ A)).Nonempty) ∧
      (∀ q ∈ ψ, (interior (Metric.laguerreCell ψ q ∩ A)).Nonempty) ∧
      (fun p ↦ Metric.laguerreCell φ p ∩ A) '' φ =
        (fun q ↦ Metric.laguerreCell ψ q ∩ A) '' ψ ∧
      ¬ ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin 2)) (z : ℝ),
        ψ = Metric.laguerreTransform lam c z '' φ := by
  intro A p₀ p₁ p₂ q₂ φ ψ
  have hq₂_wt : q₂.2 = -2 * (4 + 1 / 10000 : ℝ) := by
    dsimp [q₂]
    rw [plane_norm_sq]
    simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hp01_ne : p₀ ≠ p₁ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    norm_num [p₀, p₁] at this
  have hp02_ne : p₀ ≠ p₂ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    norm_num [p₀, p₂] at this
  have hp12_ne : p₁ ≠ p₂ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    norm_num [p₁, p₂] at this
  have hq_p0_ne : p₀ ≠ q₂ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    norm_num [p₀, q₂] at this
  have hq_p1_ne : p₁ ≠ q₂ := by
    intro h
    have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) h
    norm_num [p₁, q₂] at this
  have hφ_fin : φ.Finite := by simp [φ]
  have hψ_fin : ψ.Finite := by simp [ψ]
  have hcard : φ.ncard = ψ.ncard := by
    have h1 : φ.ncard = 3 := by
      dsimp [φ]
      rw [Set.ncard_insert_of_notMem (by simp [hp01_ne, hp02_ne]),
        Set.ncard_insert_of_notMem (by simp [hp12_ne]), Set.ncard_singleton]
    have h2 : ψ.ncard = 3 := by
      dsimp [ψ]
      rw [Set.ncard_insert_of_notMem (by simp [hp01_ne, hq_p0_ne]),
        Set.ncard_insert_of_notMem (by simp [hq_p1_ne]), Set.ncard_singleton]
    omega
  have hgp : IsGeneralPositionSiteSet 2 φ := by
    refine isGeneralPositionSiteSet_iff.mpr ⟨?_, ?_⟩
    · intro k hk V hV T hT_sub hT_mem
      have hk2 : k = 2 := by rw [Set.mem_Icc] at hk; omega
      subst hk2
      by_contra! hcard_gt
      have hT3 : 3 ≤ T.card := hcard_gt
      have hT_sub_fin : T ⊆ ({p₀, p₁, p₂} : Finset _) := by
        intro q hq
        have hqφ := hT_sub (Finset.mem_coe.mpr hq)
        simpa [φ] using hqφ
      have hT_eq : T = ({p₀, p₁, p₂} : Finset _) := by
        have hle : ({p₀, p₁, p₂} : Finset _).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
        exact Finset.eq_of_subset_of_card_le hT_sub_fin (by omega)
      rw [hT_eq] at hT_mem
      have hp0V : p₀.1 ∈ V := hT_mem p₀ (by simp)
      have hp1V : p₁.1 ∈ V := hT_mem p₁ (by simp)
      have hp2V : p₂.1 ∈ V := hT_mem p₂ (by simp)
      have hle_V : affineSpan ℝ ({p₀.1, p₂.1} : Set (EuclideanSpace ℝ (Fin 2))) ≤ V := by
        refine affineSpan_le.mpr ?_
        rintro x (rfl | rfl) <;> assumption
      have hfin1 : Module.finrank ℝ
          (affineSpan ℝ ({p₀.1, p₂.1} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
        rw [direction_affineSpan, vectorSpan_pair, vsub_eq_sub]
        refine finrank_span_singleton (sub_ne_zero.mpr fun h ↦ ?_)
        have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
        norm_num [p₀, p₂] at this
      have hdir_eq := Submodule.eq_of_le_of_finrank_le (AffineSubspace.direction_le hle_V)
        (by omega)
      have hV_eq := AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_eq
        ⟨p₀.1, mem_affineSpan ℝ (Set.mem_insert _ _)⟩ hle_V
      rw [← hV_eq, ← vsub_vadd p₁.1 p₀.1,
        AffineSubspace.vadd_mem_iff_mem_direction _ (mem_affineSpan ℝ (Set.mem_insert _ _)),
        direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hp1V
      obtain ⟨s, hs⟩ := hp1V
      have hy1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hs
      norm_num [p₀, p₁, p₂, vsub_eq_sub] at hy1
    · intro y t T hT_sub _
      have hT_sub_fin : T ⊆ ({p₀, p₁, p₂} : Finset _) := by
        intro q hq; simpa [φ] using hT_sub (Finset.mem_coe.mpr hq)
      calc T.card ≤ ({p₀, p₁, p₂} : Finset _).card := Finset.card_le_card hT_sub_fin
        _ ≤ 3 := (Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  have hp_pow : ∀ y : EuclideanSpace ℝ (Fin 2),
      Metric.laguerreWeightPower y p₀ = y 0 ^ 2 + y 1 ^ 2 ∧
      Metric.laguerreWeightPower y p₁ =
        y 0 ^ 2 - 4 * y 0 + 4 + y 1 ^ 2 - (1 / 50) * y 1 + 1 / 10000 ∧
      Metric.laguerreWeightPower y p₂ = y 0 ^ 2 - 8 * y 0 + 16 + y 1 ^ 2 ∧
      Metric.laguerreWeightPower y q₂ =
        y 0 ^ 2 - 12 * y 0 + 28 + y 1 ^ 2 + (1 / 50) * y 1 - 1 / 10000 := by
    intro y
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [Metric.laguerreWeightPower_apply, p₀, plane_norm_sq, PiLp.sub_apply]
    · simp only [Metric.laguerreWeightPower_apply, p₁, plane_norm_sq, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [Metric.laguerreWeightPower_apply, p₂, plane_norm_sq, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    · simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply]
      rw [hq₂_wt]
      simp only [q₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
  have hcell0 : Metric.laguerreCell φ p₀ ∩ A = Metric.laguerreCell ψ p₀ ∩ A := by
    ext y
    obtain ⟨h0, h1, h2, hq⟩ := hp_pow y
    simp only [Set.mem_inter_iff, Metric.mem_laguerreCell_iff, φ, ψ, Set.mem_insert_iff,
      Set.mem_singleton_iff, A, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hmin, hy0, hy1⟩
      refine ⟨fun q hq_mem ↦ ?_, hy0, hy1⟩
      have h01 := hmin p₁ (Or.inr (Or.inl rfl))
      rcases hq_mem with rfl | rfl | rfl
      · rfl
      · exact h01
      · linarith
    · rintro ⟨hmin, hy0, hy1⟩
      refine ⟨fun q hq_mem ↦ ?_, hy0, hy1⟩
      have h01 := hmin p₁ (Or.inr (Or.inl rfl))
      rcases hq_mem with rfl | rfl | rfl
      · rfl
      · exact h01
      · linarith
  have hcell1 : Metric.laguerreCell φ p₁ ∩ A = Metric.laguerreCell ψ p₁ ∩ A := by
    ext y
    obtain ⟨h0, h1, h2, hq⟩ := hp_pow y
    simp only [Set.mem_inter_iff, Metric.mem_laguerreCell_iff, φ, ψ, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨hmin, hyA⟩
      refine ⟨fun q hq_mem ↦ ?_, hyA⟩
      have h10 := hmin p₀ (Or.inl rfl)
      have h12 := hmin p₂ (Or.inr (Or.inr rfl))
      rcases hq_mem with rfl | rfl | rfl
      · exact h10
      · rfl
      · linarith
    · rintro ⟨hmin, hyA⟩
      refine ⟨fun q hq_mem ↦ ?_, hyA⟩
      have h10 := hmin p₀ (Or.inl rfl)
      have h1q := hmin q₂ (Or.inr (Or.inr rfl))
      rcases hq_mem with rfl | rfl | rfl
      · exact h10
      · rfl
      · linarith
  have hcell2 : Metric.laguerreCell φ p₂ ∩ A = Metric.laguerreCell ψ q₂ ∩ A := by
    ext y
    obtain ⟨h0, h1, h2, hq⟩ := hp_pow y
    simp only [Set.mem_inter_iff, Metric.mem_laguerreCell_iff, φ, ψ, Set.mem_insert_iff,
      Set.mem_singleton_iff, A, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨hmin, hy0, hy1⟩
      refine ⟨fun q hq_mem ↦ ?_, hy0, hy1⟩
      have h21 := hmin p₁ (Or.inr (Or.inl rfl))
      rcases hq_mem with rfl | rfl | rfl
      · linarith
      · linarith
      · rfl
    · rintro ⟨hmin, hy0, hy1⟩
      refine ⟨fun q hq_mem ↦ ?_, hy0, hy1⟩
      have hq1 := hmin p₁ (Or.inr (Or.inl rfl))
      rcases hq_mem with rfl | rfl | rfl
      · linarith
      · linarith
      · rfl
  have hball_int : ∀ {y₀ : EuclideanSpace ℝ (Fin 2)} {S : Set (EuclideanSpace ℝ (Fin 2))},
      Metric.ball y₀ (1 / 4 : ℝ) ⊆ S → (interior S).Nonempty := by
    intro y₀ S hsub
    refine ⟨y₀, interior_mono hsub ?_⟩
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self (by norm_num)
  have hint_φ : ∀ p ∈ φ, (interior (Metric.laguerreCell φ p ∩ A)).Nonempty := by
    intro p hp
    have hcoord : ∀ (y y₀ : EuclideanSpace ℝ (Fin 2)), y ∈ Metric.ball y₀ (1 / 4 : ℝ) →
        |y 0 - y₀ 0| < 1 / 4 ∧ |y 1 - y₀ 1| < 1 / 4 := by
      intro y y₀ hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h0 : |y 0 - y₀ 0| ≤ ‖y - y₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - y₀) 0
      have h1 : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
        simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - y₀) 1
      exact ⟨lt_of_le_of_lt h0 hy, lt_of_le_of_lt h1 hy⟩
    rcases hp with rfl | rfl | rfl
    · refine hball_int (y₀ := !₂[1 / 2, 0]) fun y hy ↦ ?_
      have hc := hcoord y (!₂[1 / 2, 0]) hy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero, abs_lt] at hc
      obtain ⟨h0, h1, h2, _⟩ := hp_pow y
      refine ⟨fun q hq ↦ ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rcases hq with rfl | rfl | rfl <;> linarith
    · refine hball_int (y₀ := !₂[2, 0]) fun y hy ↦ ?_
      have hc := hcoord y (!₂[2, 0]) hy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero, abs_lt] at hc
      obtain ⟨h0, h1, h2, _⟩ := hp_pow y
      refine ⟨fun q hq ↦ ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rcases hq with rfl | rfl | rfl <;> linarith
    · refine hball_int (y₀ := !₂[7 / 2, 0]) fun y hy ↦ ?_
      have hc := hcoord y (!₂[7 / 2, 0]) hy
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        sub_zero, abs_lt] at hc
      obtain ⟨h0, h1, h2, _⟩ := hp_pow y
      refine ⟨fun q hq ↦ ?_, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      rcases hq with rfl | rfl | rfl <;> linarith
  have hint_ψ : ∀ q ∈ ψ, (interior (Metric.laguerreCell ψ q ∩ A)).Nonempty := by
    intro q hq
    rcases hq with rfl | rfl | rfl
    · rw [← hcell0]; exact hint_φ p₀ (by simp [φ])
    · rw [← hcell1]; exact hint_φ p₁ (by simp [φ])
    · rw [← hcell2]; exact hint_φ p₂ (by simp [φ])
  have hdiag : (fun p ↦ Metric.laguerreCell φ p ∩ A) '' φ =
      (fun q ↦ Metric.laguerreCell ψ q ∩ A) '' ψ := by
    ext S
    simp only [Set.mem_image, φ, ψ, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl | rfl | rfl, rfl⟩
      · exact ⟨p₀, Or.inl rfl, hcell0.symm⟩
      · exact ⟨p₁, Or.inr (Or.inl rfl), hcell1.symm⟩
      · exact ⟨q₂, Or.inr (Or.inr rfl), hcell2.symm⟩
    · rintro ⟨q, rfl | rfl | rfl, rfl⟩
      · exact ⟨p₀, Or.inl rfl, hcell0⟩
      · exact ⟨p₁, Or.inr (Or.inl rfl), hcell1⟩
      · exact ⟨p₂, Or.inr (Or.inr rfl), hcell2⟩
  refine ⟨hφ_fin, hψ_fin, hcard, hgp, hint_φ, hint_ψ, hdiag, ?_⟩
  rintro ⟨lam, hlam, c, z, hψ_eq⟩
  have hmax_φ : ∀ a b : EuclideanSpace ℝ (Fin 2) × ℝ, a ∈ φ → b ∈ φ → ‖a.1 - b.1‖ ^ 2 ≤ 16 := by
    intro a b ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp only [p₀, p₁, p₂, plane_norm_sq, PiLp.sub_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> norm_num
  have hmin_φ : ∀ a b : EuclideanSpace ℝ (Fin 2) × ℝ, a ∈ φ → b ∈ φ → a ≠ b →
      4 + 1 / 10000 ≤ ‖a.1 - b.1‖ ^ 2 := by
    intro a b ha hb hab
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · simp [p₀, p₁, plane_norm_sq, PiLp.sub_apply]; norm_num
    · simp [p₀, p₂, plane_norm_sq, PiLp.sub_apply]; norm_num
    · simp [p₀, p₁, plane_norm_sq, PiLp.sub_apply]; norm_num
    · exact absurd rfl hab
    · simp [p₁, p₂, plane_norm_sq, PiLp.sub_apply]; norm_num
    · simp [p₀, p₂, plane_norm_sq, PiLp.sub_apply]; norm_num
    · simp [p₁, p₂, plane_norm_sq, PiLp.sub_apply]; norm_num
    · exact absurd rfl hab
  have hp0_mem : p₀ ∈ Metric.laguerreTransform lam c z '' φ := hψ_eq ▸ by simp [ψ]
  have hp1_mem : p₁ ∈ Metric.laguerreTransform lam c z '' φ := hψ_eq ▸ by simp [ψ]
  have hq2_mem : q₂ ∈ Metric.laguerreTransform lam c z '' φ := hψ_eq ▸ by simp [ψ]
  obtain ⟨a₀, ha₀φ, ha₀⟩ := hp0_mem
  obtain ⟨a₁, ha₁φ, ha₁⟩ := hp1_mem
  obtain ⟨a₂, ha₂φ, ha₂⟩ := hq2_mem
  have ha01 : a₀ ≠ a₁ := fun h ↦ hp01_ne (by rw [← ha₀, ← ha₁, h])
  have hlam_le : lam ^ 2 ≤ 1 := by
    have hdist : ‖p₀.1 - p₁.1‖ ^ 2 = lam ^ 2 * ‖a₀.1 - a₁.1‖ ^ 2 := by
      have ha₀1 : p₀.1 = lam • a₀.1 + c := congrArg Prod.fst ha₀.symm
      have ha₁1 : p₁.1 = lam • a₁.1 + c := congrArg Prod.fst ha₁.symm
      rw [ha₀1, ha₁1, show lam • a₀.1 + c - (lam • a₁.1 + c) = lam • (a₀.1 - a₁.1) by module,
        norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    have hlhs : ‖p₀.1 - p₁.1‖ ^ 2 = 4 + 1 / 10000 := by
      simp [p₀, p₁, plane_norm_sq, PiLp.sub_apply]; norm_num
    have hmin := hmin_φ a₀ a₁ ha₀φ ha₁φ ha01
    nlinarith [sq_nonneg lam]
  have hlam_ge : 2 < lam ^ 2 := by
    have hdist : ‖p₀.1 - q₂.1‖ ^ 2 = lam ^ 2 * ‖a₀.1 - a₂.1‖ ^ 2 := by
      have ha₀1 : p₀.1 = lam • a₀.1 + c := congrArg Prod.fst ha₀.symm
      have ha₂1 : q₂.1 = lam • a₂.1 + c := congrArg Prod.fst ha₂.symm
      rw [ha₀1, ha₂1, show lam • a₀.1 + c - (lam • a₂.1 + c) = lam • (a₀.1 - a₂.1) by module,
        norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
    have hlhs : ‖p₀.1 - q₂.1‖ ^ 2 = 36 + 1 / 10000 := by
      simp [p₀, q₂, plane_norm_sq, PiLp.sub_apply]; norm_num
    have hmax := hmax_φ a₀ a₂ ha₀φ ha₂φ
    nlinarith [sq_nonneg lam]
  linarith

/-- Repaired Remark 3 (`main.tex:328–330`): for `2 ≤ d`, finite site sets `φ, ψ` of equal size
in general position whose restricted cells `laguerreCell φ p ∩ A` all have nonempty interior,
if `RestrictedFacetAdj φ A` is connected and every vertex star is connected via 3-site ridges
`RestrictedRidgeAdj φ A a`, then equal restricted diagrams characterize
`ψ = Metric.laguerreTransform lam c z '' φ`. -/
theorem bounded_domain_overparameterization_repaired {d : ℕ} (hd : 2 ≤ d)
    {A : Set (EuclideanSpace ℝ (Fin d))} {φ ψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hφ_fin : φ.Finite) (hψ_fin : ψ.Finite) (hcard : φ.ncard = ψ.ncard)
    (hφ_gp : IsGeneralPositionSiteSet d φ)
    (hφ_int : ∀ p ∈ φ, (interior (Metric.laguerreCell φ p ∩ A)).Nonempty)
    (hconn : ∀ a b : φ, Relation.ReflTransGen (RestrictedFacetAdj φ A) a b)
    (hlink : ∀ a b c : φ, RestrictedFacetAdj φ A a b → RestrictedFacetAdj φ A a c →
      Relation.ReflTransGen (RestrictedRidgeAdj φ A a) b c) :
    (fun p ↦ Metric.laguerreCell φ p ∩ A) '' φ =
        (fun q ↦ Metric.laguerreCell ψ q ∩ A) '' ψ ↔
      ∃ lam > 0, ∃ (c : EuclideanSpace ℝ (Fin d)) (z : ℝ),
        ψ = Metric.laguerreTransform lam c z '' φ := by
  classical
  constructor
  · intro hdiag
    have hφ_ne : ∀ p ∈ φ, (Metric.laguerreCell φ p).Nonempty := by
      intro p hp
      obtain ⟨y, hy⟩ := hφ_int p hp
      exact ⟨y, (interior_subset hy).1⟩
    have hφ_inj : Set.InjOn Prod.fst φ := injOn_fst_of_nonempty_laguerreCell hφ_ne
    have hcell_inj_φ : Set.InjOn (fun p ↦ Metric.laguerreCell φ p ∩ A) φ := by
      intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨y, hy⟩ := hφ_int p₁ hp₁
      have hy1 : y ∈ Metric.openLaguerreCell φ p₁ :=
        interior_laguerreCell_subset_openLaguerreCell hp₁ hφ_inj
          (interior_mono Set.inter_subset_left hy)
      have hy2 : y ∈ Metric.openLaguerreCell φ p₂ :=
        interior_laguerreCell_subset_openLaguerreCell hp₂ hφ_inj
          (interior_mono Set.inter_subset_left (heq ▸ hy))
      by_contra hne
      exact Set.disjoint_left.mp (Metric.disjoint_openLaguerreCell hp₁ hp₂ hne) hy1 hy2
    let Fφ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hφ_fin.toFinset
    let Fψ : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := hψ_fin.toFinset
    have hFφ_coe : (Fφ : Set (EuclideanSpace ℝ (Fin d) × ℝ)) = φ := hφ_fin.coe_toFinset
    have hFψ_coe : (Fψ : Set (EuclideanSpace ℝ (Fin d) × ℝ)) = ψ := hψ_fin.coe_toFinset
    have hmem_F : ∀ {q}, q ∈ φ ↔ q ∈ Fφ := fun {q} ↦ by
      rw [← hFφ_coe, Finset.mem_coe]
    have hcard_fin : Fφ.card = Fψ.card := by
      have h1 : φ.ncard = Fφ.card := by rw [← hFφ_coe, Set.ncard_coe_finset]
      have h2 : ψ.ncard = Fψ.card := by rw [← hFψ_coe, Set.ncard_coe_finset]
      linarith
    have himg_eq : Fψ.image (fun q ↦ Metric.laguerreCell ψ q ∩ A) =
        Fφ.image (fun p ↦ Metric.laguerreCell φ p ∩ A) := by
      refine Finset.coe_injective ?_
      simpa [Finset.coe_image, hFφ_coe, hFψ_coe] using hdiag.symm
    have hcard_img : (Fψ.image (fun q ↦ Metric.laguerreCell ψ q ∩ A)).card = Fψ.card := by
      rw [himg_eq, Finset.card_image_of_injOn (hFφ_coe ▸ hcell_inj_φ), hcard_fin]
    have hcell_inj_ψ_fin : Set.InjOn (fun q ↦ Metric.laguerreCell ψ q ∩ A) (Fψ : Set _) :=
      Finset.card_image_iff.mp hcard_img
    have hcell_inj_ψ : Set.InjOn (fun q ↦ Metric.laguerreCell ψ q ∩ A) ψ := by
      rwa [hFψ_coe] at hcell_inj_ψ_fin
    have hex_to : ∀ p : φ, ∃! q : ψ,
        Metric.laguerreCell φ p.1 ∩ A = Metric.laguerreCell ψ q.1 ∩ A := by
      intro p
      have hmem : Metric.laguerreCell φ p.1 ∩ A ∈
          (fun q ↦ Metric.laguerreCell ψ q ∩ A) '' ψ := hdiag ▸ ⟨p.1, p.2, rfl⟩
      rcases hmem with ⟨q, hqψ, hq_eq⟩
      dsimp only at hq_eq
      refine ⟨⟨q, hqψ⟩, hq_eq.symm, ?_⟩
      rintro ⟨q', hq'ψ⟩ hq'_eq
      ext1
      exact hcell_inj_ψ hq'ψ hqψ (hq'_eq.symm.trans hq_eq.symm)
    have hex_from : ∀ q : ψ, ∃! p : φ,
        Metric.laguerreCell φ p.1 ∩ A = Metric.laguerreCell ψ q.1 ∩ A := by
      intro q
      have hmem : Metric.laguerreCell ψ q.1 ∩ A ∈
          (fun p ↦ Metric.laguerreCell φ p ∩ A) '' φ := hdiag.symm ▸ ⟨q.1, q.2, rfl⟩
      rcases hmem with ⟨p, hpφ, hp_eq⟩
      dsimp only at hp_eq
      refine ⟨⟨p, hpφ⟩, hp_eq, ?_⟩
      rintro ⟨p', hp'φ⟩ hp'_eq
      ext1
      exact hcell_inj_φ hp'φ hpφ (hp'_eq.trans hp_eq.symm)
    choose toFun hto_spec using fun p ↦ (hex_to p).exists
    choose invFun hinv_spec using fun q ↦ (hex_from q).exists
    let f : φ ≃ ψ :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun p ↦ (hex_from (toFun p)).unique (hinv_spec (toFun p)) (hto_spec p)
        right_inv := fun q ↦ (hex_to (invFun q)).unique (hto_spec (invFun q)) (hinv_spec q) }
    have hf : ∀ p : φ, Metric.laguerreCell φ p.1 ∩ A = Metric.laguerreCell ψ (f p).1 ∩ A :=
      hto_spec
    have hψ_ne : ∀ q ∈ ψ, (Metric.laguerreCell ψ q).Nonempty := by
      intro q hq
      obtain ⟨p, hp_eq⟩ := (hex_from ⟨q, hq⟩).exists
      obtain ⟨y, hy⟩ := hφ_int p.1 p.2
      exact ⟨y, (hp_eq ▸ interior_subset hy).1⟩
    have hψ_inj : Set.InjOn Prod.fst ψ := injOn_fst_of_nonempty_laguerreCell hψ_ne
    have hfacet_spec : ∀ a b : φ, RestrictedFacetAdj φ A a b →
        0 < edgeScale f a b ∧
          (f a).1.1 - (f b).1.1 = edgeScale f a b • (a.1.1 - b.1.1) ∧
          edgeScale f a b * (‖a.1.1‖ ^ 2 - ‖b.1.1‖ ^ 2 + a.1.2 - b.1.2) =
            ‖(f a).1.1‖ ^ 2 - ‖(f b).1.1‖ ^ 2 + (f a).1.2 - (f b).1.2 := by
      intro a b hab
      obtain ⟨y₀, hy₀A, hy₀a, hy₀b, hy₀_strict⟩ := hab.2
      let G : Finset (EuclideanSpace ℝ (Fin d) × ℝ) := (Fφ.erase a.1).erase b.1
      let U : Set (EuclideanSpace ℝ (Fin d)) :=
        interior A ∩ ⋂ q ∈ G,
          {y | Metric.laguerreWeightPower y a.1 < Metric.laguerreWeightPower y q}
      have hU_open : IsOpen U := isOpen_interior.inter
        (G.finite_toSet.isOpen_biInter fun q _ ↦ isOpen_lt
          (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const)
          (((continuous_id.sub continuous_const).norm.pow 2).add continuous_const))
      have hy₀U : y₀ ∈ U := by
        refine ⟨hy₀A, ?_⟩
        simp only [mem_iInter, mem_ofPred_eq, G, Finset.mem_erase]
        intro q ⟨hqb, hqa, hqF⟩
        exact hy₀_strict q (hFφ_coe ▸ hqF) hqa hqb
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open y₀ hy₀U
      have heq_ba : Metric.laguerreWeightPower y₀ b.1 = Metric.laguerreWeightPower y₀ a.1 :=
        le_antisymm (hy₀b a.1 a.2) (hy₀a b.1 b.2)
      have hba : ∀ y ∈ Metric.ball y₀ δ,
          (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreHalfSpace a.1 b.1) := by
        intro y hy
        refine ⟨fun h ↦
          Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
            (h b.1 b.2),
          fun h q hqφ ↦ ?_⟩
        by_cases hqa : q = a.1
        · subst hqa; rfl
        · by_cases hqb : q = b.1
          · subst hqb
            exact
              Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mpr h
          · have hqG : q ∈ G := Finset.mem_erase.mpr ⟨hqb, Finset.mem_erase.mpr
              ⟨hqa, hmem_F.mp hqφ⟩⟩
            exact (mem_iInter₂.mp (hδ_sub hy).2 q hqG).le
      have hbb : ∀ y ∈ Metric.ball y₀ δ,
          (y ∈ Metric.laguerreCell φ b.1 ↔ y ∈ Metric.laguerreHalfSpace b.1 a.1) := by
        intro y hy
        refine ⟨fun h ↦
          Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mp
            (h a.1 a.2),
          fun h q hqφ ↦ ?_⟩
        have hba_le : Metric.laguerreWeightPower y b.1 ≤ Metric.laguerreWeightPower y a.1 :=
          Metric.laguerreWeightPower_le_laguerreWeightPower_iff_mem_laguerreHalfSpace.mpr h
        by_cases hqa : q = a.1
        · subst hqa; exact hba_le
        · by_cases hqb : q = b.1
          · subst hqb; rfl
          · have hqG : q ∈ G := Finset.mem_erase.mpr ⟨hqb, Finset.mem_erase.mpr
              ⟨hqa, hmem_F.mp hqφ⟩⟩
            exact hba_le.trans (mem_iInter₂.mp (hδ_sub hy).2 q hqG).le
      have hfa : ∀ y ∈ Metric.ball y₀ δ,
          (y ∈ Metric.laguerreCell φ a.1 ↔ y ∈ Metric.laguerreCell ψ (f a).1) := by
        intro y hy
        have hyA : y ∈ A := interior_subset (hδ_sub hy).1
        have heq := hf a
        constructor
        · intro h
          have : y ∈ Metric.laguerreCell ψ (f a).1 ∩ A := heq ▸ ⟨h, hyA⟩
          exact this.1
        · intro h
          have : y ∈ Metric.laguerreCell φ a.1 ∩ A := heq.symm ▸ ⟨h, hyA⟩
          exact this.1
      have hfb : ∀ y ∈ Metric.ball y₀ δ,
          (y ∈ Metric.laguerreCell φ b.1 ↔ y ∈ Metric.laguerreCell ψ (f b).1) := by
        intro y hy
        have hyA : y ∈ A := interior_subset (hδ_sub hy).1
        have heq := hf b
        constructor
        · intro h
          have : y ∈ Metric.laguerreCell ψ (f b).1 ∩ A := heq ▸ ⟨h, hyA⟩
          exact this.1
        · intro h
          have : y ∈ Metric.laguerreCell φ b.1 ∩ A := heq.symm ▸ ⟨h, hyA⟩
          exact this.1
      have hab_fst : a.1.1 ≠ b.1.1 := fun h ↦
        hab.1 (Subtype.ext (hφ_inj a.2 b.2 h))
      exact edgeScale_spec_of_ball_eq f hψ_inj hab.1 hab_fst hδ hy₀a hy₀b hba hbb hfa hfb
    have hridge_eq : ∀ a u v : φ, RestrictedRidgeAdj φ A a u v →
        edgeScale f a u = edgeScale f a v := by
      intro a u v huv
      rcases huv with ⟨hau, hav, huv_ne, y₀, hy₀A, hy₀a, hy₀u, hy₀v, hy₀_strict⟩
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀A
      have hF_cover : ∀ y ∈ Metric.ball y₀ 1, ∃ q ∈ Fφ, y ∈ Metric.laguerreCell φ q := by
        intro y _
        have hFφ_ne : Fφ.Nonempty := ⟨a.1, hmem_F.mp a.2⟩
        obtain ⟨q, hqF, hq_min⟩ := Fφ.exists_min_image (Metric.laguerreWeightPower y) hFφ_ne
        exact ⟨q, hqF, fun r hr ↦ hq_min r (hmem_F.mp hr)⟩
      have hF_mem : ∀ q ∈ φ, ∀ y ∈ Metric.ball y₀ 1, y ∈ Metric.laguerreCell φ q → q ∈ Fφ :=
        fun q hq _ _ _ ↦ hmem_F.mp hq
      have hadj_au : RestrictedFacetAdj φ A a u := by
        obtain ⟨y, hy_δ, hya, hyu, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp
          hφ_inj hau hav huv_ne hδ hy₀a hy₀u hy₀v hy₀_strict hFφ_coe.le one_pos hF_cover hF_mem
        exact ⟨hau, y, hδ_sub hy_δ, hya, hyu, hstrict⟩
      have hadj_av : RestrictedFacetAdj φ A a v := by
        obtain ⟨y, hy_δ, hya, hyv, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp
          hφ_inj hav hau huv_ne.symm hδ hy₀a hy₀v hy₀u
          (fun q hq hqa hqv hqu ↦ hy₀_strict q hq hqa hqu hqv) hFφ_coe.le one_pos hF_cover
          hF_mem
        exact ⟨hav, y, hδ_sub hy_δ, hya, hyv, hstrict⟩
      have hadj_uv : RestrictedFacetAdj φ A u v := by
        have heq_au : Metric.laguerreWeightPower y₀ u.1 = Metric.laguerreWeightPower y₀ a.1 :=
          le_antisymm (hy₀u a.1 a.2) (hy₀a u.1 u.2)
        obtain ⟨y, hy_δ, hyu, hyv, hstrict⟩ := twoSite_witness_in_ball_of_threeSite hd hφ_gp
          hφ_inj huv_ne hau.symm hav.symm hδ hy₀u hy₀v hy₀a
          (fun q hq hqu hqv hqa ↦ heq_au ▸ hy₀_strict q hq hqa hqu hqv) hFφ_coe.le one_pos
          hF_cover hF_mem
        exact ⟨huv_ne, y, hδ_sub hy_δ, hyu, hyv, hstrict⟩
      exact edgeScale_eq_of_twoSiteAdj_triangle hd hφ_gp hφ_inj f hau hav huv_ne
        (hfacet_spec a u hadj_au).2.1 (hfacet_spec a v hadj_av).2.1
        (hfacet_spec u v hadj_uv).2.1
    have hconst_star : ∀ a b c : φ, RestrictedFacetAdj φ A a b → RestrictedFacetAdj φ A a c →
        edgeScale f a b = edgeScale f a c := by
      intro a b c hab hac
      have hind : ∀ x : φ, Relation.ReflTransGen (RestrictedRidgeAdj φ A a) b x →
          edgeScale f a b = edgeScale f a x := by
        intro x hx
        induction hx with
        | refl => rfl
        | @tail u x _ hux ih => exact ih.trans (hridge_eq a u x hux)
      exact hind c (hlink a b c hab hac)
    exact extract_laguerreTransform_of_connected f (RestrictedFacetAdj φ A)
      (fun _ _ h ↦ restrictedFacetAdj_symm h) hconn hfacet_spec hconst_star
  · rintro ⟨lam, hlam, c, z, rfl⟩
    ext S
    simp only [Set.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨Metric.laguerreTransform lam c z p, ⟨p, hp, rfl⟩, ?_⟩
      rw [Metric.laguerreCell_image_laguerreTransform hlam c z φ p]
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨p, hp, ?_⟩
      rw [Metric.laguerreCell_image_laguerreTransform hlam c z φ p]

private lemma plane_inner_bd {x y : EuclideanSpace ℝ (Fin 2)} :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma not_collinear_of_det_ne_zero {a b c : EuclideanSpace ℝ (Fin 2)}
    (hdet : (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) ≠ 0) :
    ∀ V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)),
      Module.finrank ℝ V.direction ≤ 1 → a ∈ V → b ∈ V → c ∈ V → False := by
  intro V hV ha hb hc
  have hba : b - a ∈ V.direction := AffineSubspace.vsub_mem_direction hb ha
  have hca : c - a ∈ V.direction := AffineSubspace.vsub_mem_direction hc ha
  have hli : LinearIndependent ℝ ![b - a, c - a] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hg
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hg0 : g 0 = 0 := by
      by_contra hne
      apply hdet
      calc (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
          = (g 0)⁻¹ * ((g 0 * (b 0 - a 0)) * (c 1 - a 1) -
              (g 0 * (b 1 - a 1)) * (c 0 - a 0)) := by field_simp [hne]
        _ = (g 0)⁻¹ * (-(g 1 * (c 0 - a 0)) * (c 1 - a 1) -
              (-(g 1 * (c 1 - a 1))) * (c 0 - a 0)) := by
            rw [show g 0 * (b 0 - a 0) = -(g 1 * (c 0 - a 0)) by linarith,
              show g 0 * (b 1 - a 1) = -(g 1 * (c 1 - a 1)) by linarith]
        _ = 0 := by ring
    have hg1 : g 1 = 0 := by
      rw [hg0, zero_mul, zero_add] at h0 h1
      by_contra hne
      apply hdet
      have hc0 : c 0 - a 0 = 0 := (mul_eq_zero.mp h0).resolve_left hne
      have hc1 : c 1 - a 1 = 0 := (mul_eq_zero.mp h1).resolve_left hne
      rw [hc0, hc1]; ring
    fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range ![b - a, c - a]) ≤ V.direction :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by fin_cases i <;> assumption)
  have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range ![b - a, c - a])) = 2 := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card hli
  have hle := Submodule.finrank_mono hspan
  omega

/-- Unconditional non-vacuity witness for `bounded_domain_overparameterization_repaired`
(`main.tex:328–330`): on `A = [-3, 3]²`, the 4-site zero-weight configuration
`{(0, 0), (2, 0), (0, 2), (-1, -1)}` is finite, in general position, has nonempty restricted cell
interiors, connected restricted facet graph `RestrictedFacetAdj`, and connected vertex-star
ridge links `RestrictedRidgeAdj`. -/
theorem bounded_domain_overparameterization_repaired_nonvacuity :
    let A : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | y 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ y 1 ∈ Set.Icc (-3 : ℝ) 3}
    let q₀ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 0], 0)
    let q₁ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[2, 0], 0)
    let q₂ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[0, 2], 0)
    let q₃ : EuclideanSpace ℝ (Fin 2) × ℝ := (!₂[-1, -1], 0)
    let φ : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := {q₀, q₁, q₂, q₃}
    φ.Finite ∧
      IsGeneralPositionSiteSet 2 φ ∧
      (∀ p ∈ φ, (interior (Metric.laguerreCell φ p ∩ A)).Nonempty) ∧
      (∀ a b : φ, Relation.ReflTransGen (RestrictedFacetAdj φ A) a b) ∧
      (∀ a b c : φ, RestrictedFacetAdj φ A a b → RestrictedFacetAdj φ A a c →
        Relation.ReflTransGen (RestrictedRidgeAdj φ A a) b c) := by
  intro A q₀ q₁ q₂ q₃ φ
  have hφ_fin : φ.Finite := by simp [φ]
  have h01 : q₀ ≠ q₁ := by
    intro h; have := congrArg (fun x ↦ x.1 0) h; dsimp only [q₀, q₁] at this; norm_num at this
  have h02 : q₀ ≠ q₂ := by
    intro h; have := congrArg (fun x ↦ x.1 1) h; dsimp only [q₀, q₂] at this; norm_num at this
  have h03 : q₀ ≠ q₃ := by
    intro h; have := congrArg (fun x ↦ x.1 0) h; dsimp only [q₀, q₃] at this; norm_num at this
  have h12 : q₁ ≠ q₂ := by
    intro h; have := congrArg (fun x ↦ x.1 0) h; dsimp only [q₁, q₂] at this; norm_num at this
  have h13 : q₁ ≠ q₃ := by
    intro h; have := congrArg (fun x ↦ x.1 0) h; dsimp only [q₁, q₃] at this; norm_num at this
  have h23 : q₂ ≠ q₃ := by
    intro h; have := congrArg (fun x ↦ x.1 0) h; dsimp only [q₂, q₃] at this; norm_num at this
  have hgp : IsGeneralPositionSiteSet 2 φ := by
    rw [isGeneralPositionSiteSet_iff]
    refine ⟨fun k hk V hV T hT hTV ↦ ?_, fun y t T hT hTy ↦ ?_⟩
    · have hk2 : k = 2 := by have := Set.mem_Icc.mp hk; omega
      subst hk2
      by_contra! hgt
      obtain ⟨S, hST, hS3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ T.card)
      have hsub : ∀ p ∈ S, p = q₀ ∨ p = q₁ ∨ p = q₂ ∨ p = q₃ := fun p hp ↦ by
        simpa [φ, mem_insert_iff, mem_singleton_iff] using hT (hST hp)
      have hnot3 : ∀ a b c : EuclideanSpace ℝ (Fin 2) × ℝ,
          a ∈ S → b ∈ S → c ∈ S → a ≠ b → a ≠ c → b ≠ c →
          ((b.1 0 - a.1 0) * (c.1 1 - a.1 1) - (b.1 1 - a.1 1) * (c.1 0 - a.1 0) ≠ 0) →
          False := fun a b c ha hb hc hab hac hbc hdet ↦
        not_collinear_of_det_ne_zero hdet V hV (hTV a (hST ha)) (hTV b (hST hb))
          (hTV c (hST hc))
      have hcard_le2 : ∀ a b : EuclideanSpace ℝ (Fin 2) × ℝ,
          (∀ p ∈ S, p = a ∨ p = b) → False := fun a b hab ↦ by
        have hle : S.card ≤ ({a, b} : Finset _).card :=
          Finset.card_le_card fun p hp ↦ by
            rcases hab p hp with rfl | rfl <;> simp
        have h2c : ({a, b} : Finset _).card ≤ 2 := Finset.card_le_two
        omega
      have hmem3 : ∀ a b c d : EuclideanSpace ℝ (Fin 2) × ℝ,
          (∀ p ∈ S, p = a ∨ p = b ∨ p = c ∨ p = d) → d ∉ S →
          a ∈ S ∧ b ∈ S ∧ c ∈ S := by
        intro a b c d hforall hd
        have hp3 : ∀ p ∈ S, p = a ∨ p = b ∨ p = c := fun p hp ↦ by
          rcases hforall p hp with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd hp hd
        refine ⟨?_, ?_, ?_⟩
        · by_contra ha
          exact hcard_le2 b c fun p hp ↦ (hp3 p hp).resolve_left (fun h ↦ ha (h ▸ hp))
        · by_contra hb
          exact hcard_le2 a c fun p hp ↦ by
            rcases hp3 p hp with h | h | h
            · exact Or.inl h
            · exact absurd (h ▸ hp) hb
            · exact Or.inr h
        · by_contra hc
          exact hcard_le2 a b fun p hp ↦ by
            rcases hp3 p hp with h | h | h
            · exact Or.inl h
            · exact Or.inr h
            · exact absurd (h ▸ hp) hc
      by_cases h3 : q₃ ∈ S
      · by_cases h2 : q₂ ∈ S
        · by_cases h1 : q₁ ∈ S
          · exact hnot3 q₁ q₂ q₃ h1 h2 h3 h12 h13 h23 (by dsimp only [q₁, q₂, q₃]; norm_num)
          · obtain ⟨h0, h2', h3'⟩ := hmem3 q₀ q₂ q₃ q₁
              (fun p hp ↦ by rcases hsub p hp with h | h | h | h <;> tauto) h1
            exact hnot3 q₀ q₂ q₃ h0 h2' h3' h02 h03 h23 (by dsimp only [q₀, q₂, q₃]; norm_num)
        · obtain ⟨h0, h1', h3'⟩ := hmem3 q₀ q₁ q₃ q₂
            (fun p hp ↦ by rcases hsub p hp with h | h | h | h <;> tauto) h2
          exact hnot3 q₀ q₁ q₃ h0 h1' h3' h01 h03 h13 (by dsimp only [q₀, q₁, q₃]; norm_num)
      · obtain ⟨h0, h1', h2'⟩ := hmem3 q₀ q₁ q₂ q₃ hsub h3
        exact hnot3 q₀ q₁ q₂ h0 h1' h2' h01 h02 h12 (by dsimp only [q₀, q₁, q₂]; norm_num)
    · by_contra! hgt
      have hsub : T ⊆ {q₀, q₁, q₂, q₃} := fun p hp ↦ by
        simpa [φ, mem_insert_iff, mem_singleton_iff] using hT hp
      have hcard4 : ({q₀, q₁, q₂, q₃} : Finset _).card ≤ 4 := by
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        exact Finset.card_le_two
      have hTeq : T = {q₀, q₁, q₂, q₃} :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have e0 : Metric.laguerreWeightPower y q₀ = t := hTy q₀ (hTeq ▸ by simp)
      have e1 : Metric.laguerreWeightPower y q₁ = t := hTy q₁ (hTeq ▸ by simp)
      have e2 : Metric.laguerreWeightPower y q₂ = t := hTy q₂ (hTeq ▸ by simp)
      have e3 : Metric.laguerreWeightPower y q₃ = t := hTy q₃ (hTeq ▸ by simp)
      dsimp only [q₀, q₁, q₂, q₃] at e0 e1 e2 e3
      simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e0 e1 e2 e3
      ring_nf at e0 e1 e2 e3
      linarith
  have hintA : IsOpen {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Set.Ioo (-3 : ℝ) 3 ∧ y 1 ∈ Set.Ioo (-3 : ℝ) 3} :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hintA_sub : {y : EuclideanSpace ℝ (Fin 2) |
      y 0 ∈ Set.Ioo (-3 : ℝ) 3 ∧ y 1 ∈ Set.Ioo (-3 : ℝ) 3} ⊆ interior A :=
    interior_maximal (fun y hy ↦ ⟨Ioo_subset_Icc_self hy.1, Ioo_subset_Icc_self hy.2⟩) hintA
  have hφ_int : ∀ p ∈ φ, (interior (Metric.laguerreCell φ p ∩ A)).Nonempty := by
    intro p hp
    have hball_sub : ∀ (x : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r →
        Metric.ball x r ⊆ Metric.laguerreCell φ p ∩ A →
        (interior (Metric.laguerreCell φ p ∩ A)).Nonempty := fun x r hr hsub ↦
      ⟨x, interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self hr)⟩
    rcases hp with rfl | rfl | rfl | rfl
    · refine hball_sub (!₂[0, 0]) (1 / 4) (by norm_num) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy0 : |y 0| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[0, 0]) 0).trans_lt hy
      have hy1 : |y 1| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[0, 0]) 1).trans_lt hy
      obtain ⟨hy0a, hy0b⟩ := abs_lt.mp hy0
      obtain ⟨hy1a, hy1b⟩ := abs_lt.mp hy1
      refine ⟨fun q hq ↦ ?_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; nlinarith)
    · refine hball_sub (!₂[2, 0]) (1 / 4) (by norm_num) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy0 : |y 0 - 2| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[2, 0]) 0).trans_lt hy
      have hy1 : |y 1| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[2, 0]) 1).trans_lt hy
      obtain ⟨hy0a, hy0b⟩ := abs_lt.mp hy0
      obtain ⟨hy1a, hy1b⟩ := abs_lt.mp hy1
      refine ⟨fun q hq ↦ ?_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; nlinarith)
    · refine hball_sub (!₂[0, 2]) (1 / 4) (by norm_num) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy0 : |y 0| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[0, 2]) 0).trans_lt hy
      have hy1 : |y 1 - 2| < 1 / 4 := by
        simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (y - !₂[0, 2]) 1).trans_lt hy
      obtain ⟨hy0a, hy0b⟩ := abs_lt.mp hy0
      obtain ⟨hy1a, hy1b⟩ := abs_lt.mp hy1
      refine ⟨fun q hq ↦ ?_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; nlinarith)
    · refine hball_sub (!₂[-1, -1]) (1 / 4) (by norm_num) fun y hy ↦ ?_
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy0 : |y 0 + 1| < 1 / 4 := by
        simpa [Real.norm_eq_abs, sub_eq_add_neg] using
          (PiLp.norm_apply_le (y - !₂[-1, -1]) 0).trans_lt hy
      have hy1 : |y 1 + 1| < 1 / 4 := by
        simpa [Real.norm_eq_abs, sub_eq_add_neg] using
          (PiLp.norm_apply_le (y - !₂[-1, -1]) 1).trans_lt hy
      obtain ⟨hy0a, hy0b⟩ := abs_lt.mp hy0
      obtain ⟨hy1a, hy1b⟩ := abs_lt.mp hy1
      refine ⟨fun q hq ↦ ?_, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
      rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; nlinarith)
  have hridge012 : ∀ a b c : φ,
      ({a.1, b.1, c.1} : Set _) = {q₀, q₁, q₂} → a ≠ b → a ≠ c → b ≠ c →
      RestrictedRidgeAdj φ A a b c := by
    intro a b c hset hab hac hbc
    refine ⟨hab, hac, hbc, !₂[1, 1], hintA_sub (by norm_num), ?_, ?_, ?_,
      fun q hq hqa hqb hqc ↦ ?_⟩
    · intro q hq
      have ha : a.1 ∈ ({q₀, q₁, q₂} : Set _) := hset ▸ by simp
      rcases ha with ha | ha | ha <;> rw [ha] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hb : b.1 ∈ ({q₀, q₁, q₂} : Set _) := hset ▸ by simp
      rcases hb with hb | hb | hb <;> rw [hb] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hc : c.1 ∈ ({q₀, q₁, q₂} : Set _) := hset ▸ by simp
      rcases hc with hc | hc | hc <;> rw [hc] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · have ha : a.1 ∈ ({q₀, q₁, q₂} : Set _) := hset ▸ by simp
      have hq3 : q = q₃ := by
        by_contra hne3
        have hq012 : q ∈ ({q₀, q₁, q₂} : Set _) := by
          rcases hq with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact absurd rfl hne3
        rw [← hset] at hq012
        rcases hq012 with h | h | h
        · exact hqa h
        · exact hqb h
        · exact hqc h
      rw [hq3]
      rcases ha with ha | ha | ha <;> rw [ha] <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
  have hridge013 : ∀ a b c : φ,
      ({a.1, b.1, c.1} : Set _) = {q₀, q₁, q₃} → a ≠ b → a ≠ c → b ≠ c →
      RestrictedRidgeAdj φ A a b c := by
    intro a b c hset hab hac hbc
    refine ⟨hab, hac, hbc, !₂[1, -2], hintA_sub (by norm_num), ?_, ?_, ?_,
      fun q hq hqa hqb hqc ↦ ?_⟩
    · intro q hq
      have ha : a.1 ∈ ({q₀, q₁, q₃} : Set _) := hset ▸ by simp
      rcases ha with ha | ha | ha <;> rw [ha] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hb : b.1 ∈ ({q₀, q₁, q₃} : Set _) := hset ▸ by simp
      rcases hb with hb | hb | hb <;> rw [hb] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hc : c.1 ∈ ({q₀, q₁, q₃} : Set _) := hset ▸ by simp
      rcases hc with hc | hc | hc <;> rw [hc] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · have ha : a.1 ∈ ({q₀, q₁, q₃} : Set _) := hset ▸ by simp
      have hq2 : q = q₂ := by
        by_contra hne2
        have hq013 : q ∈ ({q₀, q₁, q₃} : Set _) := by
          rcases hq with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd rfl hne2
          · exact Or.inr (Or.inr rfl)
        rw [← hset] at hq013
        rcases hq013 with h | h | h
        · exact hqa h
        · exact hqb h
        · exact hqc h
      rw [hq2]
      rcases ha with ha | ha | ha <;> rw [ha] <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
  have hridge023 : ∀ a b c : φ,
      ({a.1, b.1, c.1} : Set _) = {q₀, q₂, q₃} → a ≠ b → a ≠ c → b ≠ c →
      RestrictedRidgeAdj φ A a b c := by
    intro a b c hset hab hac hbc
    refine ⟨hab, hac, hbc, !₂[-2, 1], hintA_sub (by norm_num), ?_, ?_, ?_,
      fun q hq hqa hqb hqc ↦ ?_⟩
    · intro q hq
      have ha : a.1 ∈ ({q₀, q₂, q₃} : Set _) := hset ▸ by simp
      rcases ha with ha | ha | ha <;> rw [ha] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hb : b.1 ∈ ({q₀, q₂, q₃} : Set _) := hset ▸ by simp
      rcases hb with hb | hb | hb <;> rw [hb] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq
      have hc : c.1 ∈ ({q₀, q₂, q₃} : Set _) := hset ▸ by simp
      rcases hc with hc | hc | hc <;> rw [hc] <;> rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · have ha : a.1 ∈ ({q₀, q₂, q₃} : Set _) := hset ▸ by simp
      have hq1 : q = q₁ := by
        by_contra hne1
        have hq023 : q ∈ ({q₀, q₂, q₃} : Set _) := by
          rcases hq with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd rfl hne1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        rw [← hset] at hq023
        rcases hq023 with h | h | h
        · exact hqa h
        · exact hqb h
        · exact hqc h
      rw [hq1]
      rcases ha with ha | ha | ha <;> rw [ha] <;>
        (dsimp only [q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
  let s₀ : φ := ⟨q₀, by simp [φ]⟩
  let s₁ : φ := ⟨q₁, by simp [φ]⟩
  let s₂ : φ := ⟨q₂, by simp [φ]⟩
  let s₃ : φ := ⟨q₃, by simp [φ]⟩
  have hs01 : s₀ ≠ s₁ := fun h ↦ h01 (congrArg Subtype.val h)
  have hs02 : s₀ ≠ s₂ := fun h ↦ h02 (congrArg Subtype.val h)
  have hs03 : s₀ ≠ s₃ := fun h ↦ h03 (congrArg Subtype.val h)
  have hfacet01 : RestrictedFacetAdj φ A s₀ s₁ := by
    refine ⟨hs01, !₂[1, 0], hintA_sub (by norm_num), ?_, ?_, fun q hq hq0 hq1 ↦ ?_⟩
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₀, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₁, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hq0
      · exact absurd rfl hq1
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
  have hfacet02 : RestrictedFacetAdj φ A s₀ s₂ := by
    refine ⟨hs02, !₂[0, 1], hintA_sub (by norm_num), ?_, ?_, fun q hq hq0 hq2 ↦ ?_⟩
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₀, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₂, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hq0
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
      · exact absurd rfl hq2
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
  have hfacet03 : RestrictedFacetAdj φ A s₀ s₃ := by
    refine ⟨hs03, !₂[-1 / 2, -1 / 2], hintA_sub (by norm_num), ?_, ?_, fun q hq hq0 hq3 ↦ ?_⟩
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₀, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · intro q hq; rcases hq with rfl | rfl | rfl | rfl <;>
        (dsimp only [s₃, q₀, q₁, q₂, q₃];
         simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num)
    · rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hq0
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
      · dsimp only [s₀, q₀, q₁, q₂, q₃]
        simp only [Metric.laguerreWeightPower_apply, plane_norm_sq, PiLp.sub_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] ; norm_num
      · exact absurd rfl hq3
  have hconn0 : ∀ x : φ, Relation.ReflTransGen (RestrictedFacetAdj φ A) s₀ x := by
    rintro ⟨x, hx⟩
    rcases hx with rfl | rfl | rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hfacet01
    · exact Relation.ReflTransGen.single hfacet02
    · exact Relation.ReflTransGen.single hfacet03
  have htriple_eq : ∀ (u v w x y z : EuclideanSpace ℝ (Fin 2) × ℝ),
      u ≠ v → u ≠ w → v ≠ w →
      u ∈ ({x, y, z} : Set _) → v ∈ ({x, y, z} : Set _) → w ∈ ({x, y, z} : Set _) →
      ({u, v, w} : Set _) = {x, y, z} := by
    intro u v w x y z huv huw hvw hu hv hw
    refine Set.Subset.antisymm (fun p hp ↦ ?_) (fun p hp ↦ ?_)
    · rcases hp with rfl | rfl | rfl <;> assumption
    · rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
        rcases hw with rfl | rfl | rfl <;>
        first
        | exact absurd rfl huv
        | exact absurd rfl huw
        | exact absurd rfl hvw
        | (rcases hp with rfl | rfl | rfl <;> simp)
  have hstep : ∀ u v w : φ, u ≠ v → u ≠ w → v ≠ w →
      (u = s₀ ∨ v = s₀ ∨ w = s₀) → RestrictedRidgeAdj φ A u v w := by
    intro u v w huv huw hvw hs0_mem
    have huv' : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
    have huw' : u.1 ≠ w.1 := fun h ↦ huw (Subtype.ext h)
    have hvw' : v.1 ≠ w.1 := fun h ↦ hvw (Subtype.ext h)
    by_cases h3 : u ≠ s₃ ∧ v ≠ s₃ ∧ w ≠ s₃
    · refine hridge012 u v w (htriple_eq u.1 v.1 w.1 q₀ q₁ q₂ huv' huw' hvw' ?_ ?_ ?_) huv huw hvw
      · rcases u.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr h); exact absurd (Subtype.ext h : u = s₃) h3.1]
      · rcases v.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr h); exact absurd (Subtype.ext h : v = s₃) h3.2.1]
      · rcases w.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
          exact Or.inr (Or.inr h); exact absurd (Subtype.ext h : w = s₃) h3.2.2]
    · by_cases h2 : u ≠ s₂ ∧ v ≠ s₂ ∧ w ≠ s₂
      · refine hridge013 u v w (htriple_eq u.1 v.1 w.1 q₀ q₁ q₃ huv' huw' hvw' ?_ ?_ ?_)
          huv huw hvw
        · rcases u.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
            exact absurd (Subtype.ext h : u = s₂) h2.1; exact Or.inr (Or.inr h)]
        · rcases v.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
            exact absurd (Subtype.ext h : v = s₂) h2.2.1; exact Or.inr (Or.inr h)]
        · rcases w.2 with h | h | h | h <;> [exact Or.inl h; exact Or.inr (Or.inl h);
            exact absurd (Subtype.ext h : w = s₂) h2.2.2; exact Or.inr (Or.inr h)]
      · have hs12 : s₁ ≠ s₂ := fun h ↦ h12 (congrArg Subtype.val h)
        have hs13 : s₁ ≠ s₃ := fun h ↦ h13 (congrArg Subtype.val h)
        have hs23 : s₂ ≠ s₃ := fun h ↦ h23 (congrArg Subtype.val h)
        have hneq_s1 : ∀ x y z : φ, x ≠ y → x ≠ z → y ≠ z →
            ¬(x ≠ s₃ ∧ y ≠ s₃ ∧ z ≠ s₃) → ¬(x ≠ s₂ ∧ y ≠ s₂ ∧ z ≠ s₂) →
            (x = s₀ ∨ y = s₀ ∨ z = s₀) → x ≠ s₁ := by
          rintro x y z _ _ _ hx3 hx2 hx0 rfl
          rcases hx0 with h0 | rfl | rfl
          · exact hs01.symm h0
          · have hz3 : z = s₃ := by
              by_contra hn; exact hx3 ⟨hs13, hs03, hn⟩
            have hz2 : z = s₂ := by
              by_contra hn; exact hx2 ⟨hs12, hs02, hn⟩
            exact hs23 (hz2.symm.trans hz3)
          · have hy3 : y = s₃ := by
              by_contra hn; exact hx3 ⟨hs13, hn, hs03⟩
            have hy2 : y = s₂ := by
              by_contra hn; exact hx2 ⟨hs12, hn, hs02⟩
            exact hs23 (hy2.symm.trans hy3)
        have hs0_vuw : v = s₀ ∨ u = s₀ ∨ w = s₀ := by
          rcases hs0_mem with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        have hs0_wuv : w = s₀ ∨ u = s₀ ∨ v = s₀ := by
          rcases hs0_mem with h | h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
          · exact Or.inl h
        have h1 : u ≠ s₁ ∧ v ≠ s₁ ∧ w ≠ s₁ :=
          ⟨hneq_s1 u v w huv huw hvw h3 h2 hs0_mem,
           hneq_s1 v u w huv.symm hvw huw
             (fun h ↦ h3 ⟨h.2.1, h.1, h.2.2⟩) (fun h ↦ h2 ⟨h.2.1, h.1, h.2.2⟩) hs0_vuw,
           hneq_s1 w u v huw.symm hvw.symm huv
             (fun h ↦ h3 ⟨h.2.1, h.2.2, h.1⟩) (fun h ↦ h2 ⟨h.2.1, h.2.2, h.1⟩) hs0_wuv⟩
        refine hridge023 u v w (htriple_eq u.1 v.1 w.1 q₀ q₂ q₃ huv' huw' hvw' ?_ ?_ ?_)
          huv huw hvw
        · rcases u.2 with h | h | h | h <;> [exact Or.inl h;
            exact absurd (Subtype.ext h : u =
              s₁) h1.1; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
        · rcases v.2 with h | h | h | h <;> [exact Or.inl h;
            exact absurd (Subtype.ext h : v =
              s₁) h1.2.1; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
        · rcases w.2 with h | h | h | h <;> [exact Or.inl h;
            exact absurd (Subtype.ext h : w =
              s₁) h1.2.2; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)]
  have : Std.Symm (RestrictedFacetAdj φ A) := ⟨fun _ _ h ↦ restrictedFacetAdj_symm h⟩
  refine ⟨hφ_fin, hgp, hφ_int, fun a b ↦ ?_, fun a b c hab hac ↦ ?_⟩
  · exact Relation.ReflTransGen.trans (symm (hconn0 a)) (hconn0 b)
  · by_cases hbc : b = c
    · subst hbc; exact Relation.ReflTransGen.refl
    · by_cases hs0 : a = s₀ ∨ b = s₀ ∨ c = s₀
      · exact Relation.ReflTransGen.single (hstep a b c hab.1 hac.1 hbc hs0)
      · push Not at hs0
        exact (Relation.ReflTransGen.single
          (hstep a b s₀ hab.1 hs0.1 hs0.2.1 (Or.inr (Or.inr rfl)))).trans
          (Relation.ReflTransGen.single
          (hstep a s₀ c hs0.1 hac.1 hs0.2.2.symm (Or.inr (Or.inl rfl))))

end RemarkThreeBoundedDomain

end Papers.arxiv_2606_02065
end
