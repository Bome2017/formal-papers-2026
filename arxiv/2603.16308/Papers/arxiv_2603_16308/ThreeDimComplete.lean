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

public import Papers.arxiv_2603_16308.ThreeDimArithmetic

import Mathlib.Data.Fin.VecNotation

/-!
# Three-Dimensional Half-Space Fixing and Affine Completeness (`M³`)

Formalizes Theorem `thm:9` (`main.tex:453-459`), the final affine-completeness theorem
(`main.tex:463-470`), and its arbitrary-arity generalization (`main.tex:472`) from Adam Trybus,
*"Three-Dimensional Affine Spatial Logics"* (`arXiv:2603.16308`), together with the parameter-free
counterexample clarifying `thm:9` and non-degenerate intended-domain witnesses.

## Main results
* `no_parameter_free_fixing_formula`: Disproof showing that no parameter-free 1-variable
  `L_{conv, ≤}`-formula can uniquely fix a rational half-space in `Mⁿ` (`n ≥ 1`), because
  reflection across its bounding hyperplane is a rational affine automorphism sending `h ↦ hᶜ ≠ h`.
* `exists_fixing_formula_wrt_frame`: Theorem `thm:9` (`main.tex:453-459`, with explicit coordinate
  frame parameters): for every 3D coordinate frame `f` and every rational open half-space `h` in
  `M³`, there is a parameter-free `L_{conv, ≤}`-formula `ψ` uniquely fixing `h` relative to `f`.
* `exists_affine_complete_formula_tuple_three`: Arbitrary-arity 3D affine completeness
  (`main.tex:472`): every `k`-tuple of regions in `M³` satisfies an `L_{conv, ≤}`-formula `φ`
  whose satisfying `k`-tuples are pairwise affine-equivalent.
* `exists_affine_complete_formula_three`: Final Theorem (`main.tex:463-470`): every region
  `r ∈ ROQ(ℝ³)` satisfies an `L_{conv, ≤}`-formula `φ` whose satisfying regions are pairwise
  affine-equivalent.
-/

public section

namespace Papers.arxiv_2603_16308

open FirstOrder FirstOrder.Language Set Matrix

section ParameterFreeImpossibility

/-- For any rational open half-space `h : ROQ n`, there is a rational affine equivalence
`τ : RatAffineEquiv n` mapping `h` to its complement `hᶜ`. -/
theorem exists_ratAffineEquiv_map_compl {n : ℕ} {h : ROQ n} (hh : ROQ.IsRationalHalfSpace h) :
    ∃ τ : RatAffineEquiv n, τ.mapROQ h = hᶜ := by
  obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hh
  have hex : ∃ i₀ : Fin n, a i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact ha (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let p₀ : Fin n → ℚ := fun i => if i = i₀ then c / a i₀ else 0
  have hp₀ : ∑ i : Fin n, a i * p₀ i = c := by
    have hterm : ∀ i : Fin n, a i * p₀ i = if i = i₀ then c else 0 := by
      intro i
      by_cases hi : i = i₀
      · subst hi; simp [p₀, mul_div_cancel₀ _ hi₀]
      · simp [p₀, hi]
    simp [hterm]
  let τ : RatAffineEquiv n :=
    { mat := -1
      invMat := -1
      inv_mul := by simp
      mul_inv := by simp
      trans := (2 : ℚ) • p₀ }
  refine ⟨τ, ?_⟩
  have hτ_apply : ∀ (x : EuclideanSpace ℝ (Fin n)) (i : Fin n),
      τ.toAffineEquiv x i = -x i + 2 * (p₀ i : ℝ) := by
    intro x i
    rw [RatAffineEquiv.toAffineEquiv_apply]
    have hterm : ∀ j : Fin n, (((-1 : Matrix (Fin n) (Fin n) ℚ) i j : ℚ) : ℝ) * x j =
        if j = i then -x j else 0 := by
      intro j
      by_cases hji : j = i
      · subst hji; simp [Matrix.one_apply_eq]
      · have hij : i ≠ j := Ne.symm hji
        simp [hji, Matrix.one_apply_ne hij]
    simp only [τ, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply,
      smul_eq_mul, Rat.cast_mul, Rat.cast_ofNat]
  have hτ_dot : ∀ x : EuclideanSpace ℝ (Fin n),
      ratDot a (τ.toAffineEquiv x) = -ratDot a x + 2 * (c : ℝ) := by
    intro x
    rw [ratDot_eq_sum, ratDot_eq_sum]
    have h1 : ∑ i : Fin n, (a i : ℝ) * (τ.toAffineEquiv x i) =
        -(∑ i : Fin n, (a i : ℝ) * x i) + 2 * (∑ i : Fin n, (a i : ℝ) * (p₀ i : ℝ)) := by
      simp_rw [hτ_apply, mul_add, mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have hpR : (∑ i : Fin n, (a i : ℝ) * (p₀ i : ℝ)) = (c : ℝ) := by exact_mod_cast hp₀
    rw [hpR]
  have hτ_inv : τ.symm = τ := by
    apply RatAffineEquiv.ext
    · simp only [RatAffineEquiv.symm_mat, τ]
    · simp only [RatAffineEquiv.symm_invMat, τ]
    · simp only [RatAffineEquiv.symm_trans, τ, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]
  apply SetLike.coe_injective
  rw [RatAffineEquiv.coe_mapROQ, ROQ.rationalHalfSpace_compl, ROQ.coe_rationalHalfSpace,
    ROQ.coe_rationalHalfSpace]
  ext y
  rw [mem_rationalHalfSpaceSet_iff, ratDot_neg_left, Rat.cast_neg]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_rationalHalfSpaceSet_iff] at hx
    rw [hτ_dot]
    linarith
  · intro hy
    refine ⟨τ.toAffineEquiv y, ?_, ?_⟩
    · rw [mem_rationalHalfSpaceSet_iff, hτ_dot]
      linarith
    · have h := AffineEquiv.apply_symm_apply τ.toAffineEquiv y
      rwa [RatAffineEquiv.toAffineEquiv_symm_eq, hτ_inv] at h

/-- Disproof clarifying Theorem `thm:9` (`main.tex:453-459`): no parameter-free 1-variable
`L_{conv, ≤}`-formula can uniquely characterize a rational half-space `h` in `Mⁿ`, because any
formula satisfied by `h` is also satisfied by its complement `hᶜ ≠ h`. -/
theorem no_parameter_free_fixing_formula {n : ℕ} (h : ROQ n) (hh : ROQ.IsRationalHalfSpace h)
    (φ : spatialLang.Formula (Fin 1)) (hsat : φ.Realize ![h]) :
    ¬ (∀ h' : ROQ n, φ.Realize ![h'] → h' = h) := by
  intro huniq
  obtain ⟨τ, hτ⟩ := exists_ratAffineEquiv_map_compl hh
  have hsat_c : φ.Realize ![hᶜ] := by
    have harg : (fun i : Fin 1 => τ.mapROQ (![h] i)) = ![hᶜ] := by
      funext i; fin_cases i; exact hτ
    have hreal := (τ.realize_formula φ ![h]).mpr hsat
    rwa [harg] at hreal
  have heq : hᶜ = h := huniq hᶜ hsat_c
  have hbot : h = ⊥ := by
    have hinf : h ⊓ hᶜ = ⊥ := inf_compl_eq_bot
    rwa [heq, inf_idem] at hinf
  exact ROQ.isRationalHalfSpace_ne_bot hh hbot

end ParameterFreeImpossibility

section ThreeDimHalfSpaceFixing

/-- Auxiliary predicate in `M³`: two rational half-spaces have parallel or coincident bounding
planes. -/
def ParallelOrSame3D (h₁ h₂ : ROQ 3) : Prop :=
  ROQ.IsRationalHalfSpace h₁ ∧ ROQ.IsRationalHalfSpace h₂ ∧
    (IsParallelHalfSpaces h₁ h₂ ∨ h₁ = h₂ ∨ h₁ = h₂ᶜ)

/-- First-order definability of `ParallelOrSame3D` in `M³`. -/
theorem spatialDef_parallelOrSame3D {α : Type*} (i j : α) :
    SpatialDef 3 (fun v : α → ROQ 3 => ParallelOrSame3D (v i) (v j)) :=
  (spatialDef_isRationalHalfSpace i).and ((spatialDef_isRationalHalfSpace j).and
    ((spatialDef_isParallelHalfSpaces i j).or ((spatialDef_eq i j).or (spatialDef_eq_compl i j))))

/-- First-order definable predicate fixing the rational open half-space `{x + β y + γ z > δ}`
(when `pos = true`) or `{x + β y + γ z < δ}` (when `pos = false`) with respect to a 3D coordinate
frame `f`. -/
def FixHalfSpaceX (β γ δ : ℚ) (pos : Bool) (f : Fin 4 → ROQ 3) (h : ROQ 3) : Prop :=
  IsFrame3D f ∧ ROQ.IsRationalHalfSpace h ∧
  RatAxis3D δ f h ∧
  (∃ uX uY : ROQ 3,
    ParallelOrSame3D uX (f 0) ∧ RatAxis3D (δ - β) f uX ∧
    ParallelOrSame3D uY (f 1) ∧ PointOnBoundary ![f 0, f 3, f 2] uY ∧
    PointOnBoundary ![uX, uY, f 2] h) ∧
  (∃ vX vZ : ROQ 3,
    ParallelOrSame3D vX (f 0) ∧ RatAxis3D (δ - γ) f vX ∧
    ParallelOrSame3D vZ (f 2) ∧ PointOnBoundary ![f 0, f 1, f 3] vZ ∧
    PointOnBoundary ![vX, f 1, vZ] h) ∧
  (∃ w : ROQ 3,
    RatAxis3D (δ + 1) f w ∧
    if pos then PointInHalfSpace ![w, f 1, f 2] h
    else PointInHalfSpace ![w, f 1, f 2] hᶜ)

/-- First-order definability of `FixHalfSpaceX` in `M³`. -/
theorem spatialDef_fixHalfSpaceX (β γ δ : ℚ) (pos : Bool) {α : Type*}
    (fIdx : Fin 4 → α) (iH : α) :
    SpatialDef 3 (fun v : α → ROQ 3 =>
      FixHalfSpaceX β γ δ pos (fun k => v (fIdx k)) (v iH)) := by
  let Pu : ((α ⊕ Fin 2) → ROQ 3) → Prop := fun w =>
    ParallelOrSame3D (w (Sum.inr 0)) (w (Sum.inl (fIdx 0))) ∧
    RatAxis3D (δ - β) (fun k => w (Sum.inl (fIdx k))) (w (Sum.inr 0)) ∧
    ParallelOrSame3D (w (Sum.inr 1)) (w (Sum.inl (fIdx 1))) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 3)), w (Sum.inl (fIdx 2))]
      (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inr 0), w (Sum.inr 1), w (Sum.inl (fIdx 2))] (w (Sum.inl iH))
  have hPu : SpatialDef 3 Pu := by
    have h1 := spatialDef_parallelOrSame3D (Sum.inr (0 : Fin 2)) (Sum.inl (fIdx 0))
    have h2 := spatialDef_ratAxis3D (δ - β) (fun k => Sum.inl (fIdx k)) (Sum.inr (0 : Fin 2))
    have h3 := spatialDef_parallelOrSame3D (Sum.inr (1 : Fin 2)) (Sum.inl (fIdx 1))
    have h4 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl (fIdx 0), Sum.inl (fIdx 3), Sum.inl (fIdx 2)] (Sum.inr (1 : Fin 2))
    have h5 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2), Sum.inl (fIdx 2)] (Sum.inl iH)
    refine spatialDef_congr (h1.and (h2.and (h3.and (h4.and h5)))) (fun w => ?_)
    have hvec : ∀ (x y z : α ⊕ Fin 2), (fun k : Fin 3 => w (![x, y, z] k)) = ![w x, w y, w z] := by
      intro x y z; funext k; fin_cases k <;> rfl
    simp only [Pu, hvec]
  have hExU : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ uX uY : ROQ 3,
        ParallelOrSame3D uX (v (fIdx 0)) ∧ RatAxis3D (δ - β) (fun k => v (fIdx k)) uX ∧
        ParallelOrSame3D uY (v (fIdx 1)) ∧
        PointOnBoundary ![v (fIdx 0), v (fIdx 3), v (fIdx 2)] uY ∧
        PointOnBoundary ![uX, uY, v (fIdx 2)] (v iH)) := by
    refine spatialDef_congr hPu.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, hu⟩
    · rintro ⟨uX, uY, h⟩; exact ⟨![uX, uY], h⟩
  let Pv : ((α ⊕ Fin 2) → ROQ 3) → Prop := fun w =>
    ParallelOrSame3D (w (Sum.inr 0)) (w (Sum.inl (fIdx 0))) ∧
    RatAxis3D (δ - γ) (fun k => w (Sum.inl (fIdx k))) (w (Sum.inr 0)) ∧
    ParallelOrSame3D (w (Sum.inr 1)) (w (Sum.inl (fIdx 2))) ∧
    PointOnBoundary ![w (Sum.inl (fIdx 0)), w (Sum.inl (fIdx 1)), w (Sum.inl (fIdx 3))]
      (w (Sum.inr 1)) ∧
    PointOnBoundary ![w (Sum.inr 0), w (Sum.inl (fIdx 1)), w (Sum.inr 1)] (w (Sum.inl iH))
  have hPv : SpatialDef 3 Pv := by
    have h1 := spatialDef_parallelOrSame3D (Sum.inr (0 : Fin 2)) (Sum.inl (fIdx 0))
    have h2 := spatialDef_ratAxis3D (δ - γ) (fun k => Sum.inl (fIdx k)) (Sum.inr (0 : Fin 2))
    have h3 := spatialDef_parallelOrSame3D (Sum.inr (1 : Fin 2)) (Sum.inl (fIdx 2))
    have h4 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inl (fIdx 0), Sum.inl (fIdx 1), Sum.inl (fIdx 3)] (Sum.inr (1 : Fin 2))
    have h5 := spatialDef_pointOnBoundary (n := 3)
      ![Sum.inr (0 : Fin 2), Sum.inl (fIdx 1), Sum.inr (1 : Fin 2)] (Sum.inl iH)
    refine spatialDef_congr (h1.and (h2.and (h3.and (h4.and h5)))) (fun w => ?_)
    have hvec : ∀ (x y z : α ⊕ Fin 2), (fun k : Fin 3 => w (![x, y, z] k)) = ![w x, w y, w z] := by
      intro x y z; funext k; fin_cases k <;> rfl
    simp only [Pv, hvec]
  have hExV : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ vX vZ : ROQ 3,
        ParallelOrSame3D vX (v (fIdx 0)) ∧ RatAxis3D (δ - γ) (fun k => v (fIdx k)) vX ∧
        ParallelOrSame3D vZ (v (fIdx 2)) ∧
        PointOnBoundary ![v (fIdx 0), v (fIdx 1), v (fIdx 3)] vZ ∧
        PointOnBoundary ![vX, v (fIdx 1), vZ] (v iH)) := by
    refine spatialDef_congr hPv.exists_tuple (fun v => ?_)
    constructor
    · rintro ⟨u, hu⟩; exact ⟨u 0, u 1, hu⟩
    · rintro ⟨vX, vZ, h⟩; exact ⟨![vX, vZ], h⟩
  have hExW : SpatialDef 3 (fun v : α → ROQ 3 =>
      ∃ w : ROQ 3, RatAxis3D (δ + 1) (fun k => v (fIdx k)) w ∧
        if pos then PointInHalfSpace ![w, v (fIdx 1), v (fIdx 2)] (v iH)
        else PointInHalfSpace ![w, v (fIdx 1), v (fIdx 2)] (v iH)ᶜ) := by
    have hrat := spatialDef_ratAxis3D (δ + 1) (fun k => some (fIdx k)) none
    cases pos with
    | true =>
      have hpt : SpatialDef 3 (fun w : Option α → ROQ 3 =>
          PointInHalfSpace ![w none, w (some (fIdx 1)), w (some (fIdx 2))] (w (some iH))) :=
        spatialDef_congr (spatialDef_pointInHalfSpace (n := 3)
            ![none, some (fIdx 1), some (fIdx 2)] (some iH)) (fun w => by
          have : (fun k : Fin 3 => w (![none, some (fIdx 1), some (fIdx 2)] k)) =
              ![w none, w (some (fIdx 1)), w (some (fIdx 2))] := by
            funext k; fin_cases k <;> rfl
          rw [this])
      exact spatialDef_congr (hrat.and hpt).exists_var (fun v => by simp)
    | false =>
      have hptc : SpatialDef 3 (fun w : Option α → ROQ 3 =>
          PointInHalfSpace ![w none, w (some (fIdx 1)), w (some (fIdx 2))] (w (some iH))ᶜ) := by
        have hbody : SpatialDef 3 (fun u : Option (Option α) → ROQ 3 =>
            u none = (u (some (some iH)))ᶜ ∧
            PointInHalfSpace ![u (some none), u (some (some (fIdx 1))), u (some (some (fIdx 2)))]
              (u none)) :=
          (spatialDef_eq_compl none (some (some iH))).and
            (spatialDef_congr (spatialDef_pointInHalfSpace (n := 3)
                ![some none, some (some (fIdx 1)), some (some (fIdx 2))] none) (fun u => by
              have : (fun k : Fin 3 =>
                  u (![some none, some (some (fIdx 1)), some (some (fIdx 2))] k)) =
                  ![u (some none), u (some (some (fIdx 1))), u (some (some (fIdx 2)))] := by
                funext k; fin_cases k <;> rfl
              rw [this]))
        exact spatialDef_congr hbody.exists_var (fun w => by
          constructor
          · rintro ⟨c, hc, hp⟩
            simp only [Option.elim'_none, Option.elim'_some] at hc hp
            rw [← hc]; exact hp
          · intro hp; exact ⟨(w (some iH))ᶜ, rfl, hp⟩)
      exact spatialDef_congr (hrat.and hptc).exists_var (fun v => by simp)
  exact (spatialDef_isFrame3D fIdx).and ((spatialDef_isRationalHalfSpace iH).and
    ((spatialDef_ratAxis3D δ fIdx iH).and (hExU.and (hExV.and hExW))))

private theorem isNCorner3_of_det {a₁ a₂ a₃ : Fin 3 → ℚ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) (c₁ c₂ c₃ : ℚ)
    (hdet : (Matrix.of ![a₁, a₂, a₃]).det ≠ 0) :
    IsNCorner ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃] := by
  let aV : Fin 3 → (Fin 3 → ℚ) := ![a₁, a₂, a₃]
  have haV : ∀ i : Fin 3, aV i ≠ 0 := fun i => by fin_cases i <;> assumption
  have hfn : ![ROQ.rationalHalfSpace a₁ ha₁ c₁,
      ROQ.rationalHalfSpace a₂ ha₂ c₂, ROQ.rationalHalfSpace a₃ ha₃ c₃] =
      fun i : Fin 3 => ROQ.rationalHalfSpace (aV i) (haV i) (![c₁, c₂, c₃] i) := by
    funext i; fin_cases i <;> rfl
  rw [hfn, isNCorner_iff_det_ne_zero haV ![c₁, c₂, c₃] ]
  exact hdet

/-- Exact algebraic characterization of `FixHalfSpaceX` on the standard 3D frame `stdFrame3`. -/
theorem fixHalfSpaceX_stdFrame3_iff (β γ δ : ℚ) (pos : Bool) (h : ROQ 3) :
    FixHalfSpaceX β γ δ pos stdFrame3 h ↔
      h = ROQ.rationalHalfSpace (if pos then ![1, β, γ] else ![-1, -β, -γ])
        (by cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this)
        (if pos then δ else -δ) := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hne1 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 1; simp at this
  have hne2 : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 2; simp at this
  have hne3 : (![-1, -1, -1] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  have hneT : (if pos then (![1, β, γ] : Fin 3 → ℚ) else ![-1, -β, -γ]) ≠ 0 := by
    cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this
  have hcor032 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
      ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1), ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] :=
    isNCorner3_of_det hne0 hne3 hne2 0 (-1) 0 (by rw [Matrix.det_fin_three]; norm_num)
  have hcor013 : IsNCorner ![ROQ.rationalHalfSpace ![1, 0, 0] hne0 0,
      ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace ![-1, -1, -1] hne3 (-1)] :=
    isNCorner3_of_det hne0 hne1 hne3 0 0 (-1) (by rw [Matrix.det_fin_three]; norm_num)
  constructor
  · rintro ⟨_, _, hrat, ⟨uX, uY, huX_par, huX_rat, huY_par, huY_pt, hpt_u⟩,
      ⟨vX, vZ, hvX_par, hvX_rat, hvZ_par, hvZ_pt, hpt_v⟩, ⟨w, hw_rat, hsign⟩⟩
    obtain ⟨a, ha, c, rfl, ha0, hdiv⟩ := (ratAxis3D_stdFrame3_iff δ h).mp hrat
    obtain ⟨aX, haX, cX, rfl, haX0, hdivX⟩ := (ratAxis3D_stdFrame3_iff (δ - β) uX).mp huX_rat
    obtain ⟨aY, haY, cY, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp huY_par.1
    obtain ⟨bX, hbX, dX, rfl, hbX0, hdivVX⟩ := (ratAxis3D_stdFrame3_iff (δ - γ) vX).mp hvX_rat
    obtain ⟨bZ, hbZ, dZ, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hvZ_par.1
    obtain ⟨aW, haW, cW, rfl, haW0, hdivW⟩ := (ratAxis3D_stdFrame3_iff (δ + 1) w).mp hw_rat
    have hc_eq : c = a 0 * δ := by have := (div_eq_iff ha0).mp hdiv; linarith
    -- `uX` is `{x = δ - β}`, `uY` is `{y = 1}`
    have huX_prop : ∃ q : ℚ, q ≠ 0 ∧ ![1, 0, 0] = q • aX := by
      rw [stdFrame3_zero] at huX_par
      exact (parallelOrSameBoundary_iff haX hne0 cX 0).mp huX_par.2.2
    obtain ⟨qX, hqX, hqX_eq⟩ := huX_prop
    have haX1 : aX 1 = 0 := by
      have h1 : (0 : ℚ) = qX * aX 1 := congrFun hqX_eq 1
      exact mul_left_cancel₀ hqX (by linarith)
    have haX2 : aX 2 = 0 := by
      have h2 : (0 : ℚ) = qX * aX 2 := congrFun hqX_eq 2
      exact mul_left_cancel₀ hqX (by linarith)
    have hcX_eq : cX = aX 0 * (δ - β) := by have := (div_eq_iff haX0).mp hdivX; linarith
    have huY_prop : ∃ q : ℚ, q ≠ 0 ∧ ![0, 1, 0] = q • aY := by
      rw [stdFrame3_one] at huY_par
      exact (parallelOrSameBoundary_iff haY hne1 cY 0).mp huY_par.2.2
    obtain ⟨qY, hqY, hqY_eq⟩ := huY_prop
    have haY0 : aY 0 = 0 := by
      have h0 : (0 : ℚ) = qY * aY 0 := congrFun hqY_eq 0
      exact mul_left_cancel₀ hqY (by linarith)
    have haY1 : aY 1 ≠ 0 := by
      intro h0
      have h1 : (1 : ℚ) = qY * aY 1 := congrFun hqY_eq 1
      rw [h0, mul_zero] at h1; norm_num at h1
    have haY2 : aY 2 = 0 := by
      have h2 : (0 : ℚ) = qY * aY 2 := congrFun hqY_eq 2
      exact mul_left_cancel₀ hqY (by linarith)
    rw [stdFrame3_zero, stdFrame3_three, stdFrame3_two] at huY_pt
    have hcY_eq : aY 1 = cY := by
      have := (pointOnBoundary3_iff hne0 hne3 hne2 haY 0 (-1) 0 cY hcor032 ![0, 1, 0]
        (by simp) (by simp) (by simp)).mp huY_pt
      simpa [haY0, haY2] using this
    rw [stdFrame3_two] at hpt_u
    have hcorXY : IsNCorner ![ROQ.rationalHalfSpace aX haX cX,
        ROQ.rationalHalfSpace aY haY cY, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] :=
      isNCorner3_of_det haX haY hne2 cX cY 0
        (by rw [Matrix.det_fin_three]; simp [haX1, haX2, haY0, haY2, haX0, haY1])
    have hpt1 := (pointOnBoundary3_iff haX haY hne2 ha cX cY 0 c hcorXY ![δ - β, 1, 0]
      (by simp [haX1, haX2, hcX_eq]) (by simp [haY0, haY2, hcY_eq]) (by simp)).mp hpt_u
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, add_zero] at hpt1
    have ha1_eq : a 1 = a 0 * β := by linarith
    -- `vX` is `{x = δ - γ}`, `vZ` is `{z = 1}`
    have hvX_prop : ∃ q : ℚ, q ≠ 0 ∧ ![1, 0, 0] = q • bX := by
      rw [stdFrame3_zero] at hvX_par
      exact (parallelOrSameBoundary_iff hbX hne0 dX 0).mp hvX_par.2.2
    obtain ⟨qVX, hqVX, hqVX_eq⟩ := hvX_prop
    have hbX1 : bX 1 = 0 := by
      have h1 : (0 : ℚ) = qVX * bX 1 := congrFun hqVX_eq 1
      exact mul_left_cancel₀ hqVX (by linarith)
    have hbX2 : bX 2 = 0 := by
      have h2 : (0 : ℚ) = qVX * bX 2 := congrFun hqVX_eq 2
      exact mul_left_cancel₀ hqVX (by linarith)
    have hdX_eq : dX = bX 0 * (δ - γ) := by have := (div_eq_iff hbX0).mp hdivVX; linarith
    have hvZ_prop : ∃ q : ℚ, q ≠ 0 ∧ ![0, 0, 1] = q • bZ := by
      rw [stdFrame3_two] at hvZ_par
      exact (parallelOrSameBoundary_iff hbZ hne2 dZ 0).mp hvZ_par.2.2
    obtain ⟨qVZ, hqVZ, hqVZ_eq⟩ := hvZ_prop
    have hbZ0 : bZ 0 = 0 := by
      have h0 : (0 : ℚ) = qVZ * bZ 0 := congrFun hqVZ_eq 0
      exact mul_left_cancel₀ hqVZ (by linarith)
    have hbZ1 : bZ 1 = 0 := by
      have h1 : (0 : ℚ) = qVZ * bZ 1 := congrFun hqVZ_eq 1
      exact mul_left_cancel₀ hqVZ (by linarith)
    have hbZ2 : bZ 2 ≠ 0 := by
      intro h0
      have h2 : (1 : ℚ) = qVZ * bZ 2 := congrFun hqVZ_eq 2
      rw [h0, mul_zero] at h2; norm_num at h2
    rw [stdFrame3_zero, stdFrame3_one, stdFrame3_three] at hvZ_pt
    have hdZ_eq : bZ 2 = dZ := by
      have := (pointOnBoundary3_iff hne0 hne1 hne3 hbZ 0 0 (-1) dZ hcor013 ![0, 0, 1]
        (by simp) (by simp) (by simp)).mp hvZ_pt
      simpa [hbZ0, hbZ1] using this
    rw [stdFrame3_one] at hpt_v
    have hcorXZ : IsNCorner ![ROQ.rationalHalfSpace bX hbX dX,
        ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace bZ hbZ dZ] :=
      isNCorner3_of_det hbX hne1 hbZ dX 0 dZ
        (by rw [Matrix.det_fin_three]; simp [hbX1, hbX2, hbZ0, hbZ1, hbX0, hbZ2])
    have hpt2 := (pointOnBoundary3_iff hbX hne1 hbZ ha dX 0 dZ c hcorXZ ![δ - γ, 0, 1]
      (by simp [hbX1, hbX2, hdX_eq]) (by simp) (by simp [hbZ0, hbZ1, hdZ_eq])).mp hpt_v
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_one, mul_zero, add_zero] at hpt2
    have ha2_eq : a 2 = a 0 * γ := by linarith
    -- Disambiguate orientation using `w` at `(δ + 1, 0, 0)`
    have hcorW : IsNCorner ![ROQ.rationalHalfSpace aW haW cW,
        ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] :=
      isNCorner3_of_det haW hne1 hne2 cW 0 0 (by rw [Matrix.det_fin_three]; simp [haW0])
    have hcW_eq : cW = aW 0 * (δ + 1) := by have := (div_eq_iff haW0).mp hdivW; linarith
    rw [rationalHalfSpace_eq_iff ha hneT c (if pos then δ else -δ)]
    cases pos with
    | true =>
      simp only [↓reduceIte, stdFrame3_one, stdFrame3_two] at hsign ⊢
      have hpos := (pointInHalfSpace3_iff haW hne1 hne2 ha cW 0 0 c hcorW ![δ + 1, 0, 0]
        (by simp [hcW_eq]) (by simp) (by simp)).mp hsign
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero] at hpos
      have ha0_pos : 0 < a 0 := by linarith
      refine ⟨(a 0)⁻¹, inv_pos.mpr ha0_pos, ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [ha1_eq, inv_mul_cancel_left₀ ha0]
        · simp [ha2_eq, inv_mul_cancel_left₀ ha0]
      · simp [hc_eq, inv_mul_cancel_left₀ ha0]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, stdFrame3_one, stdFrame3_two,
        ROQ.rationalHalfSpace_compl] at hsign ⊢
      have hneg := (pointInHalfSpace3_iff haW hne1 hne2 (neg_ne_zero.mpr ha) cW 0 0 (-c) hcorW
        ![δ + 1, 0, 0] (by simp [hcW_eq]) (by simp) (by simp)).mp hsign
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Pi.neg_apply, mul_zero, add_zero] at hneg
      have ha0_neg : a 0 < 0 := by linarith
      refine ⟨-(a 0)⁻¹, neg_pos.mpr (inv_lt_zero.mpr ha0_neg), ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [ha1_eq, inv_mul_cancel_left₀ ha0]
        · simp [ha2_eq, inv_mul_cancel_left₀ ha0]
      · simp [hc_eq, inv_mul_cancel_left₀ ha0]
  · rintro rfl
    refine ⟨isFrame3D_stdFrame3, ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _, ?_, ?_, ?_, ?_⟩
    · rw [ratAxis3D_stdFrame3_iff]
      refine ⟨_, hneT, _, rfl, ?_, ?_⟩
      · cases pos <;> simp
      · cases pos <;> simp
    · let uX : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (δ - β)
      let uY : ROQ 3 := ROQ.rationalHalfSpace ![0, 1, 0] hne1 1
      refine ⟨uX, uY, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 0, ?_⟩
        rw [stdFrame3_zero, parallelOrSameBoundary_iff hne0 hne0 (δ - β) 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [ratAxis3D_stdFrame3_iff]
        exact ⟨![1, 0, 0], hne0, δ - β, rfl, by norm_num, by simp⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 1, ?_⟩
        rw [stdFrame3_one, parallelOrSameBoundary_iff hne1 hne1 1 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [stdFrame3_zero, stdFrame3_three, stdFrame3_two]
        exact (pointOnBoundary3_iff hne0 hne3 hne2 hne1 0 (-1) 0 1 hcor032 ![0, 1, 0]
          (by simp) (by simp) (by simp)).mpr (by simp)
      · rw [stdFrame3_two]
        have hcorXY : IsNCorner ![uX, uY, ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] :=
          isNCorner3_of_det hne0 hne1 hne2 (δ - β) 1 0 (by rw [Matrix.det_fin_three]; norm_num)
        exact (pointOnBoundary3_iff hne0 hne1 hne2 hneT (δ - β) 1 0 _ hcorXY ![δ - β, 1, 0]
          (by simp) (by simp) (by simp)).mpr (by cases pos <;> simp; ring)
    · let vX : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (δ - γ)
      let vZ : ROQ 3 := ROQ.rationalHalfSpace ![0, 0, 1] hne2 1
      refine ⟨vX, vZ, ?_, ?_, ?_, ?_, ?_⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 0, ?_⟩
        rw [stdFrame3_zero, parallelOrSameBoundary_iff hne0 hne0 (δ - γ) 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [ratAxis3D_stdFrame3_iff]
        exact ⟨![1, 0, 0], hne0, δ - γ, rfl, by norm_num, by simp⟩
      · refine ⟨ROQ.isRationalHalfSpace_rationalHalfSpace _ _ _,
          ((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).1 2, ?_⟩
        rw [stdFrame3_two, parallelOrSameBoundary_iff hne2 hne2 1 0]
        exact ⟨1, one_ne_zero, by simp⟩
      · rw [stdFrame3_zero, stdFrame3_one, stdFrame3_three]
        exact (pointOnBoundary3_iff hne0 hne1 hne3 hne2 0 0 (-1) 1 hcor013 ![0, 0, 1]
          (by simp) (by simp) (by simp)).mpr (by simp)
      · rw [stdFrame3_one]
        have hcorXZ : IsNCorner ![vX, ROQ.rationalHalfSpace ![0, 1, 0] hne1 0, vZ] :=
          isNCorner3_of_det hne0 hne1 hne2 (δ - γ) 0 1 (by rw [Matrix.det_fin_three]; norm_num)
        exact (pointOnBoundary3_iff hne0 hne1 hne2 hneT (δ - γ) 0 1 _ hcorXZ ![δ - γ, 0, 1]
          (by simp) (by simp) (by simp)).mpr (by cases pos <;> simp; ring)
    · let w : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0] hne0 (δ + 1)
      refine ⟨w, (ratAxis3D_stdFrame3_iff _ _).mpr ⟨![1, 0, 0], hne0, δ + 1, rfl, by norm_num,
        by simp⟩, ?_⟩
      have hcorW : IsNCorner ![w, ROQ.rationalHalfSpace ![0, 1, 0] hne1 0,
          ROQ.rationalHalfSpace ![0, 0, 1] hne2 0] :=
        isNCorner3_of_det hne0 hne1 hne2 (δ + 1) 0 0 (by rw [Matrix.det_fin_three]; norm_num)
      cases pos with
      | true =>
        simp only [↓reduceIte, stdFrame3_one, stdFrame3_two]
        exact (pointInHalfSpace3_iff hne0 hne1 hne2 hneT (δ + 1) 0 0 δ hcorW ![δ + 1, 0, 0]
          (by simp) (by simp) (by simp)).mpr (by simp)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, stdFrame3_one, stdFrame3_two,
          ROQ.rationalHalfSpace_compl]
        exact (pointInHalfSpace3_iff hne0 hne1 hne2 (neg_ne_zero.mpr hneT) (δ + 1) 0 0 (-(-δ))
          hcorW ![δ + 1, 0, 0] (by simp) (by simp) (by simp)).mpr (by simp)

/-- Helper: fixing a half-space `h` whose `0`-th normal coordinate is nonzero on `stdFrame3`. -/
private theorem exists_fixing_formula_3D_std_of_ne_zero {a : Fin 3 → ℚ} (ha : a ≠ 0) (c : ℚ)
    (ha0 : a 0 ≠ 0) :
    ∃ ψ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ h' : ROQ 3, ψ.Realize (Sum.elim stdFrame3 (fun _ => h')) ↔
        h' = ROQ.rationalHalfSpace a ha c := by
  let β : ℚ := a 1 / a 0
  let γ : ℚ := a 2 / a 0
  let δ : ℚ := c / a 0
  let pos : Bool := decide (0 < a 0)
  have hdef := spatialDef_fixHalfSpaceX β γ δ pos (fun k : Fin 4 => Sum.inl k) (Sum.inr ())
  obtain ⟨ψ, hψ⟩ := spatialDef_iff.mp hdef
  refine ⟨ψ, fun h' => ?_⟩
  rw [hψ]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [fixHalfSpaceX_stdFrame3_iff]
  have hnorm : ROQ.rationalHalfSpace a ha c =
      ROQ.rationalHalfSpace (if pos then ![1, β, γ] else ![-1, -β, -γ])
        (by cases pos <;> intro h0 <;> have := congrFun h0 0 <;> simp at this)
        (if pos then δ else -δ) := by
    rw [rationalHalfSpace_eq_iff]
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · have hp : pos = false := by simp [pos, not_lt.mpr hneg.le]
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      refine ⟨-(a 0)⁻¹, neg_pos.mpr (inv_lt_zero.mpr hneg), ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [β, div_eq_inv_mul]
        · simp [γ, div_eq_inv_mul]
      · simp [δ, div_eq_inv_mul]
    · have hp : pos = true := by simp [pos, hpos]
      simp only [hp, ↓reduceIte]
      refine ⟨(a 0)⁻¹, inv_pos.mpr hpos, ?_, ?_⟩
      · funext i; fin_cases i
        · simp [inv_mul_cancel₀ ha0]
        · simp [β, div_eq_inv_mul]
        · simp [γ, div_eq_inv_mul]
      · simp [δ, div_eq_inv_mul]
  rw [hnorm]

/-- Helper transferring a fixing formula along a frame-permuting rational affine equivalence. -/
private theorem exists_fixing_formula_3D_of_swap (τ : RatAffineEquiv 3) (perm : Fin 4 → Fin 4)
    (hframe : ∀ k : Fin 4, τ.mapROQ (stdFrame3 k) = stdFrame3 (perm k))
    (h : ROQ 3)
    (hfix : ∃ ψ₀ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ g : ROQ 3, ψ₀.Realize (Sum.elim stdFrame3 (fun _ => g)) ↔ g = τ.symm.mapROQ h) :
    ∃ ψ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ h' : ROQ 3, ψ.Realize (Sum.elim stdFrame3 (fun _ => h')) ↔ h' = h := by
  obtain ⟨ψ₀, hψ₀⟩ := hfix
  let idx : Fin 4 ⊕ Unit → Fin 4 ⊕ Unit :=
    Sum.elim (fun k => Sum.inl (perm k)) (fun u => Sum.inr u)
  have hdef₀ : SpatialDef 3 (fun u : Fin 4 ⊕ Unit → ROQ 3 => ψ₀.Realize u) :=
    spatialDef_iff.mpr ⟨ψ₀, fun _ => Iff.rfl⟩
  obtain ⟨ψ, hψ⟩ := spatialDef_iff.mp (hdef₀.comp idx)
  refine ⟨ψ, fun h' => ?_⟩
  rw [hψ]
  have hcomp : (Sum.elim stdFrame3 (fun _ => h') ∘ idx) =
      fun z : Fin 4 ⊕ Unit =>
        τ.mapROQ (Sum.elim stdFrame3 (fun _ => τ.symm.mapROQ h') z) := by
    funext z; cases z with
    | inl k => simp [idx, hframe k]
    | inr u => simp [idx, RatAffineEquiv.mapROQ_apply_symm]
  rw [hcomp, τ.realize_formula, hψ₀]
  constructor
  · intro heq
    have := congrArg τ.mapROQ heq
    simpa only [RatAffineEquiv.mapROQ_apply_symm] using this
  · rintro rfl; rfl

/-- Every rational open half-space `h : ROQ 3` is uniquely fixed with respect to `stdFrame3` by a
parameter-free `L_{conv, ≤}`-formula in 5 variables. -/
theorem exists_fixing_formula_3D_std (h : ROQ 3) (hh : ROQ.IsRationalHalfSpace h) :
    ∃ ψ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ h' : ROQ 3, ψ.Realize (Sum.elim stdFrame3 (fun _ => h')) ↔ h' = h := by
  obtain ⟨a, ha, c, rfl⟩ := ROQ.isRationalHalfSpace_iff.mp hh
  by_cases ha0 : a 0 ≠ 0
  · exact exists_fixing_formula_3D_std_of_ne_zero ha c ha0
  · push Not at ha0
    by_cases ha1 : a 1 ≠ 0
    · let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1] ]
      have hMM : M * M = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> norm_num [M]
      let sw : RatAffineEquiv 3 :=
        { mat := M
          invMat := M
          inv_mul := hMM
          mul_inv := hMM
          trans := 0 }
      have hsw_inv : sw.symm = sw := by
        apply RatAffineEquiv.ext
        · exact RatAffineEquiv.symm_mat sw
        · exact RatAffineEquiv.symm_invMat sw
        · rw [RatAffineEquiv.symm_trans]
          change -(M.mulVec 0) = 0
          rw [Matrix.mulVec_zero, neg_zero]
      have hsw_apply : ∀ (x : EuclideanSpace ℝ (Fin 3)),
          sw.toAffineEquiv x 0 = x 1 ∧ sw.toAffineEquiv x 1 = x 0 ∧
            sw.toAffineEquiv x 2 = x 2 := by
        intro x
        refine ⟨?_, ?_, ?_⟩ <;>
          (rw [RatAffineEquiv.toAffineEquiv_apply]; simp [sw, M, Fin.sum_univ_three])
      have hmap_hs : ∀ (v : Fin 3 → ℚ) (hv : v ≠ 0) (d : ℚ)
          (hv' : (![v 1, v 0, v 2] : Fin 3 → ℚ) ≠ 0),
          sw.mapROQ (ROQ.rationalHalfSpace v hv d) =
            ROQ.rationalHalfSpace ![v 1, v 0, v 2] hv' d := by
        intro v hv d hv'
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot3_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases hsw_apply x with ⟨h0, h1, h2⟩
          rw [h0, h1, h2]; linarith
        · intro hy
          refine ⟨sw.toAffineEquiv y, ?_, ?_⟩
          · rcases hsw_apply y with ⟨h0, h1, h2⟩
            rw [h0, h1, h2]; linarith
          · have h := AffineEquiv.apply_symm_apply sw.toAffineEquiv y
            rwa [RatAffineEquiv.toAffineEquiv_symm_eq, hsw_inv] at h
      have hframe : ∀ k : Fin 4, sw.mapROQ (stdFrame3 k) = stdFrame3 (![1, 0, 2, 3] k) := by
        intro k; fin_cases k
        · change sw.mapROQ (stdFrame3 0) = stdFrame3 1
          rw [stdFrame3_zero, stdFrame3_one]
          exact hmap_hs ![1, 0, 0] _ 0 _
        · change sw.mapROQ (stdFrame3 1) = stdFrame3 0
          rw [stdFrame3_one, stdFrame3_zero]
          exact hmap_hs ![0, 1, 0] _ 0 _
        · change sw.mapROQ (stdFrame3 2) = stdFrame3 2
          rw [stdFrame3_two]
          exact hmap_hs ![0, 0, 1] _ 0 _
        · change sw.mapROQ (stdFrame3 3) = stdFrame3 3
          rw [stdFrame3_three]
          exact hmap_hs ![-1, -1, -1] _ (-1) _
      refine exists_fixing_formula_3D_of_swap sw ![1, 0, 2, 3] hframe _ ?_
      have ha' : (![a 1, a 0, a 2] : Fin 3 → ℚ) ≠ 0 := fun h0 => ha1 (by simpa using congrFun h0 0)
      rw [hsw_inv, hmap_hs a ha c ha']
      exact exists_fixing_formula_3D_std_of_ne_zero ha' c (by simpa using ha1)
    · push Not at ha1
      have ha2 : a 2 ≠ 0 := fun h2 => ha (funext fun i => by fin_cases i <;> assumption)
      let M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0] ]
      have hMM : M * M = 1 := by
        ext i j
        rw [Matrix.mul_apply, Fin.sum_univ_three]
        fin_cases i <;> fin_cases j <;> norm_num [M]
      let sw : RatAffineEquiv 3 :=
        { mat := M
          invMat := M
          inv_mul := hMM
          mul_inv := hMM
          trans := 0 }
      have hsw_inv : sw.symm = sw := by
        apply RatAffineEquiv.ext
        · exact RatAffineEquiv.symm_mat sw
        · exact RatAffineEquiv.symm_invMat sw
        · rw [RatAffineEquiv.symm_trans]
          change -(M.mulVec 0) = 0
          rw [Matrix.mulVec_zero, neg_zero]
      have hsw_apply : ∀ (x : EuclideanSpace ℝ (Fin 3)),
          sw.toAffineEquiv x 0 = x 2 ∧ sw.toAffineEquiv x 1 = x 1 ∧
            sw.toAffineEquiv x 2 = x 0 := by
        intro x
        refine ⟨?_, ?_, ?_⟩ <;>
          (rw [RatAffineEquiv.toAffineEquiv_apply]; simp [sw, M, Fin.sum_univ_three])
      have hmap_hs : ∀ (v : Fin 3 → ℚ) (hv : v ≠ 0) (d : ℚ)
          (hv' : (![v 2, v 1, v 0] : Fin 3 → ℚ) ≠ 0),
          sw.mapROQ (ROQ.rationalHalfSpace v hv d) =
            ROQ.rationalHalfSpace ![v 2, v 1, v 0] hv' d := by
        intro v hv d hv'
        apply SetLike.coe_injective
        rw [RatAffineEquiv.coe_mapROQ, ROQ.coe_rationalHalfSpace, ROQ.coe_rationalHalfSpace]
        ext y
        simp only [mem_image, mem_rationalHalfSpaceSet_iff, ratDot3_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases hsw_apply x with ⟨h0, h1, h2⟩
          rw [h0, h1, h2]; linarith
        · intro hy
          refine ⟨sw.toAffineEquiv y, ?_, ?_⟩
          · rcases hsw_apply y with ⟨h0, h1, h2⟩
            rw [h0, h1, h2]; linarith
          · have h := AffineEquiv.apply_symm_apply sw.toAffineEquiv y
            rwa [RatAffineEquiv.toAffineEquiv_symm_eq, hsw_inv] at h
      have hframe : ∀ k : Fin 4, sw.mapROQ (stdFrame3 k) = stdFrame3 (![2, 1, 0, 3] k) := by
        intro k; fin_cases k
        · change sw.mapROQ (stdFrame3 0) = stdFrame3 2
          rw [stdFrame3_zero, stdFrame3_two]
          exact hmap_hs ![1, 0, 0] _ 0 _
        · change sw.mapROQ (stdFrame3 1) = stdFrame3 1
          rw [stdFrame3_one]
          exact hmap_hs ![0, 1, 0] _ 0 _
        · change sw.mapROQ (stdFrame3 2) = stdFrame3 0
          rw [stdFrame3_two, stdFrame3_zero]
          exact hmap_hs ![0, 0, 1] _ 0 _
        · change sw.mapROQ (stdFrame3 3) = stdFrame3 3
          rw [stdFrame3_three]
          exact hmap_hs ![-1, -1, -1] _ (-1) _
      refine exists_fixing_formula_3D_of_swap sw ![2, 1, 0, 3] hframe _ ?_
      have ha' : (![a 2, a 1, a 0] : Fin 3 → ℚ) ≠ 0 := fun h0 => ha2 (by simpa using congrFun h0 0)
      rw [hsw_inv, hmap_hs a ha c ha']
      exact exists_fixing_formula_3D_std_of_ne_zero ha' c (by simpa using ha2)

/-- Theorem `thm:9` (`main.tex:453-459`, with explicit coordinate-frame parameters): for every 3D
coordinate frame `f` (`IsFrame3D f`) and every rational open half-space `h : ROQ 3`, there is a
parameter-free `L_{conv, ≤}`-formula `ψ` uniquely fixing `h` with respect to `f`. -/
theorem exists_fixing_formula_wrt_frame {f : Fin 4 → ROQ 3} (hf : IsFrame3D f)
    (h : ROQ 3) (hh : ROQ.IsRationalHalfSpace h) :
    ∃ ψ : spatialLang.Formula (Fin 4 ⊕ Unit),
      ∀ h' : ROQ 3, ψ.Realize (Sum.elim f (fun _ => h')) ↔ h' = h := by
  obtain ⟨τ, hτ, _⟩ :=
    existsUnique_ratAffine_of_isOrientedSimplex (by decide) ((isFrame3D_iff f).mp hf)
  have hτ' : ∀ k : Fin 4, τ.mapROQ (stdFrame3 k) = f k := fun k => by
    rw [stdFrame3_eq_stdSimplexFrame]; exact hτ k
  have hhs' : ROQ.IsRationalHalfSpace (τ.symm.mapROQ h) := by
    have hdef := spatialDef_isRationalHalfSpace (n := 3) (() : Unit)
    obtain ⟨θ, hθ⟩ := spatialDef_iff.mp hdef
    rw [← hθ (fun _ => τ.symm.mapROQ h), τ.symm.realize_formula θ (fun _ => h), hθ]
    exact hh
  obtain ⟨ψ, hψ⟩ := exists_fixing_formula_3D_std (τ.symm.mapROQ h) hhs'
  refine ⟨ψ, fun h' => ?_⟩
  have harg : (fun z : Fin 4 ⊕ Unit => τ.symm.mapROQ (Sum.elim f (fun _ => h') z)) =
      Sum.elim stdFrame3 (fun _ => τ.symm.mapROQ h') := by
    funext z; cases z with
    | inl k => simp only [Sum.elim_inl, ← hτ' k, RatAffineEquiv.mapROQ_symm_apply]
    | inr _ => rfl
  rw [← τ.symm.realize_formula ψ (Sum.elim f (fun _ => h')), harg, hψ]
  constructor
  · intro heq
    have := congrArg τ.mapROQ heq
    simpa only [RatAffineEquiv.mapROQ_apply_symm] using this
  · rintro rfl; rfl

end ThreeDimHalfSpaceFixing

section ThreeDimAffineCompleteness

/-- Arbitrary-arity 3D affine completeness (`main.tex:472`): for every `k : ℕ` and every `k`-tuple
`r : Fin k → ROQ 3`, there exists a parameter-free `L_{conv, ≤}`-formula `φ` satisfied by `r`
such that any two `k`-tuples satisfying `φ` are affine-equivalent. -/
theorem exists_affine_complete_formula_tuple_three {k : ℕ} (r : Fin k → ROQ 3) :
    ∃ φ : spatialLang.Formula (Fin k),
      φ.Realize r ∧
      ∀ r₁ r₂ : Fin k → ROQ 3, φ.Realize r₁ → φ.Realize r₂ → AffineEquivalentTuple r₁ r₂ := by
  obtain ⟨m, hs, ts, hhs, hreq⟩ := ROQ.exists_boolTerms_halfSpaces_tuple r
  choose ψ hψ using fun i : Fin m => exists_fixing_formula_3D_std (hs i) (hhs i)
  let Pbody : ((Fin k ⊕ (Fin 4 ⊕ Fin m)) → ROQ 3) → Prop := fun w =>
    IsFrame3D (fun j : Fin 4 => w (Sum.inr (Sum.inl j))) ∧
    (∀ i : Fin m, (ψ i).Realize (Sum.elim (fun j : Fin 4 => w (Sum.inr (Sum.inl j)))
      (fun _ => w (Sum.inr (Sum.inr i))))) ∧
    (∀ j : Fin k, w (Sum.inl j) = (ts j).eval (fun i : Fin m => w (Sum.inr (Sum.inr i))))
  have hP1 : SpatialDef 3 (fun w : (Fin k ⊕ (Fin 4 ⊕ Fin m)) → ROQ 3 =>
      IsFrame3D (fun j : Fin 4 => w (Sum.inr (Sum.inl j)))) :=
    spatialDef_isFrame3D (fun j : Fin 4 => Sum.inr (Sum.inl j))
  have hP2 : SpatialDef 3 (fun w : (Fin k ⊕ (Fin 4 ⊕ Fin m)) → ROQ 3 =>
      ∀ i : Fin m, (ψ i).Realize (Sum.elim (fun j : Fin 4 => w (Sum.inr (Sum.inl j)))
        (fun _ => w (Sum.inr (Sum.inr i))))) := by
    refine spatialDef_forall_finite fun i => ?_
    have hψdef : SpatialDef 3 (fun u : Fin 4 ⊕ Unit → ROQ 3 => (ψ i).Realize u) :=
      spatialDef_iff.mpr ⟨ψ i, fun _ => Iff.rfl⟩
    let idx : Fin 4 ⊕ Unit → Fin k ⊕ (Fin 4 ⊕ Fin m) :=
      Sum.elim (fun j => Sum.inr (Sum.inl j)) (fun _ => Sum.inr (Sum.inr i))
    refine spatialDef_congr (hψdef.comp idx) (fun w => ?_)
    have hcomp : (w ∘ idx) = Sum.elim (fun j : Fin 4 => w (Sum.inr (Sum.inl j)))
        (fun _ => w (Sum.inr (Sum.inr i))) := by
      funext z; cases z <;> rfl
    rw [hcomp]
  have hP3 : SpatialDef 3 (fun w : (Fin k ⊕ (Fin 4 ⊕ Fin m)) → ROQ 3 =>
      ∀ j : Fin k, w (Sum.inl j) = (ts j).eval (fun i : Fin m => w (Sum.inr (Sum.inr i)))) := by
    refine spatialDef_forall_finite fun j => ?_
    let idx : Option (Fin m) → Fin k ⊕ (Fin 4 ⊕ Fin m) :=
      Option.elim' (Sum.inl j) (fun i => Sum.inr (Sum.inr i))
    exact spatialDef_congr ((spatialDef_boolTerm_eq (n := 3) (ts j)).comp idx) (fun _ => Iff.rfl)
  have hdef : SpatialDef 3 (fun v : Fin k → ROQ 3 =>
      ∃ u : Fin 4 ⊕ Fin m → ROQ 3, Pbody (Sum.elim v u)) :=
    (hP1.and (hP2.and hP3)).exists_tuple
  obtain ⟨φ, hφ⟩ := spatialDef_iff.mp hdef
  have hsat_r : φ.Realize r := by
    rw [hφ]
    refine ⟨Sum.elim stdFrame3 hs, isFrame3D_stdFrame3, ?_, ?_⟩
    · intro i
      simpa using (hψ i (hs i)).mpr rfl
    · intro j
      simpa using hreq j
  have hall_equiv : ∀ r' : Fin k → ROQ 3, φ.Realize r' → AffineEquivalentTuple r r' := by
    intro r' hr'
    rw [hφ] at hr'
    obtain ⟨u, hsimp, hfix, heval⟩ := hr'
    let f : Fin 4 → ROQ 3 := fun j => u (Sum.inl j)
    let gs : Fin m → ROQ 3 := fun i => u (Sum.inr i)
    obtain ⟨τ, hτ, _⟩ :=
      existsUnique_ratAffine_of_isOrientedSimplex (by decide) ((isFrame3D_iff f).mp hsimp)
    have hτ' : ∀ j : Fin 4, τ.mapROQ (stdFrame3 j) = f j := fun j => by
      rw [stdFrame3_eq_stdSimplexFrame]; exact hτ j
    have hgs : ∀ i : Fin m, gs i = τ.mapROQ (hs i) := by
      intro i
      have hi : (ψ i).Realize (Sum.elim f (fun _ => gs i)) := hfix i
      have harg : (fun z : Fin 4 ⊕ Unit =>
          τ.symm.mapROQ (Sum.elim f (fun _ => gs i) z)) =
          Sum.elim stdFrame3 (fun _ => τ.symm.mapROQ (gs i)) := by
        funext z; cases z with
        | inl j =>
          simp only [Sum.elim_inl, ← hτ' j, RatAffineEquiv.mapROQ_symm_apply]
        | inr _ => rfl
      have hi' : (ψ i).Realize (Sum.elim stdFrame3 (fun _ => τ.symm.mapROQ (gs i))) := by
        rw [← harg, τ.symm.realize_formula]
        exact hi
      have heq_i : τ.symm.mapROQ (gs i) = hs i := (hψ i _).mp hi'
      have := congrArg τ.mapROQ heq_i
      simpa only [RatAffineEquiv.mapROQ_apply_symm] using this
    have hr'eq : r' = fun j => τ.mapROQ (r j) := by
      funext j
      have h1 : r' j = (ts j).eval gs := heval j
      have h2 : gs = fun i => τ.mapROQ (hs i) := funext hgs
      rw [h1, h2, ← τ.mapROQ_boolTerm hs (ts j), ← hreq j]
    rw [hr'eq]
    exact τ.affineEquivalentTuple_mapROQ r
  refine ⟨φ, hsat_r, fun r₁ r₂ hr₁ hr₂ => ?_⟩
  exact affineEquivalentTuple_trans
    (affineEquivalentTuple_symm (hall_equiv r₁ hr₁))
    (hall_equiv r₂ hr₂)

/-- Final Theorem (`main.tex:463-470`): For every region `r : ROQ 3` in the 3D rational
polyhedral model `M³`, there exists a parameter-free `L_{conv, ≤}`-formula `φ` satisfied by `r`
such that any two regions `r₁, r₂ : ROQ 3` satisfying `φ` are affine-equivalent. -/
theorem exists_affine_complete_formula_three (r : ROQ 3) :
    ∃ φ : spatialLang.Formula (Fin 1),
      φ.Realize ![r] ∧
      ∀ r₁ r₂ : ROQ 3, φ.Realize ![r₁] → φ.Realize ![r₂] → AffineEquivalent r₁ r₂ := by
  obtain ⟨φ, hsat, huniq⟩ := exists_affine_complete_formula_tuple_three ![r]
  refine ⟨φ, hsat, fun r₁ r₂ h₁ h₂ => affineEquivalent_of_tuple_fin1 (huniq ![r₁] ![r₂] h₁ h₂)⟩

end ThreeDimAffineCompleteness

section NonVacuityWitnesses

/-- Non-degenerate intended-domain witness in `ROQ 3`: the open unit tetrahedron
`T = {x > 0, y > 0, z > 0, x + y + z < 1}` is nonempty, proper (`T ≠ ⊥`, `T ≠ ⊤`), convex, and
satisfies `exists_affine_complete_formula_three` together with `stdFrame3` satisfying `IsFrame3D`
and a concrete half-space witness for `RatAxis3D (3 / 2)` and `AddRel3D`/`MulRel3D`. -/
theorem nonvacuity_three_dim_witness :
    let T : ROQ 3 := Finset.univ.inf stdFrame3
    let h1 : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0]
      (fun h => by have := congrFun h 0; simp at this) (3 / 2)
    let h2 : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0]
      (fun h => by have := congrFun h 0; simp at this) 2
    let hSum : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0]
      (fun h => by have := congrFun h 0; simp at this) (7 / 2)
    let hProd : ROQ 3 := ROQ.rationalHalfSpace ![1, 0, 0]
      (fun h => by have := congrFun h 0; simp at this) 3
    IsFrame3D stdFrame3 ∧ T ≠ ⊥ ∧ T ≠ ⊤ ∧
      RatAxis3D (3 / 2) stdFrame3 h1 ∧
      AddRel3D stdFrame3 h1 h2 hSum ∧
      MulRel3D stdFrame3 h1 h2 hProd := by
  have hne0 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun h => by have := congrFun h 0; simp at this
  refine ⟨isFrame3D_stdFrame3,
    ((isOrientedSimplex_iff stdFrame3).mp isOrientedSimplex_stdFrame3).2.2.1, ?_, ?_, ?_, ?_⟩
  · intro htop
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈
        ((Finset.univ.inf stdFrame3 : ROQ 3) : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [htop, ROQ.coe_top]; exact mem_univ 0
    rw [ROQ.coe_finset_inf] at h0
    have h0' := mem_iInter₂.mp h0 0 (Finset.mem_univ 0)
    rw [stdFrame3_zero, ROQ.coe_rationalHalfSpace, mem_rationalHalfSpaceSet_iff, ratDot_zero,
      Rat.cast_zero] at h0'
    exact lt_irrefl 0 h0'
  · exact (ratAxis3D_stdFrame3_iff (3 / 2) _).mpr ⟨![1, 0, 0], hne0, 3 / 2, rfl, by norm_num,
      by simp⟩
  · exact (addRel3D_stdFrame3_iff hne0 hne0 hne0 (3 / 2) 2 (7 / 2)
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)
  · exact (mulRel3D_stdFrame3_iff hne0 hne0 hne0 (3 / 2) 2 3
      (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

end NonVacuityWitnesses

end Papers.arxiv_2603_16308
