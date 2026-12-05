module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roee Gross, Yitzchak Grunbaum, Matteo
   Bertuzzo, Eitan Yaakobi, Alberto Ravagnani, "Optimal Codes for the Coverage Depth Problem and
   the Performance of Random Codes", arXiv:2610.07370 (v1), https://arxiv.org/abs/2610.07370.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Matroid.ProjectiveGeometry
public import PaperLib.Combinatorics.Matroid.Truncation
public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import PaperLib.Combinatorics.MatroidHodge.LorentzianSupport
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Combinatorics.MatroidHodge.LorentzianLogConcave
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Truncated Projective Geometry Matroid, Lorentzian Log-Concavity, and GL(r, q) Averaging

This file formalizes the matroid and Lorentzian log-concavity optimization engine from Section 6
of the paper:

- The rank-$t$ truncation $M_{r,t}$ (`projTruncMatroid`) of the projective geometry matroid
  $\mathrm{PG}(r-1, \mathbb{F}_q)$, its basis-generating polynomial $g_{r,t}$
  (`projTruncBasisPoly`), rank, base characterization, homogeneity, Lorentzianity, non-vanishing,
  and log-concavity on the positive orthant.
- The exact basis count $(t!) \, g_{r,t}(\mathbf{1}) = \prod_{i=0}^{t-1} \frac{q^r - q^i}{q - 1}$
  for $t \le r$.
- The transitive action `projGLAction` of $\mathrm{GL}_r(\mathbb{F}_q)$ on
  $\mathbb{P}(\mathbb{F}_q^r)$, invariance of $M_{r,t}$ and $g_{r,t}$, and constancy of the
  orbit average `glOrbitAvg`.
- The main upper bound `projTruncBasisPoly_eval_le_one`: $g_{r,t}(m) \le g_{r,t}(\mathbf{1})$
  for every nonnegative multiplicity vector $m$ with $\sum_p m(p) \le |\mathbb{P}(\mathbb{F}_q^r)|$.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_07370

open scoped BigOperators LinearAlgebra.Projectivization

section ProjTruncMatroid

variable (F : Type*) [Field F] (r t : ℕ)

/-- The rank-$t$ truncation $M_{r,t}$ of the projective geometry matroid on
$\mathbb{P}_F(F^r)$. -/
def projTruncMatroid : Matroid (ℙ F (Fin r → F)) :=
  (Matroid.projGeomMatroid F (Fin r → F)).truncation t

/-- Definitional unfolding of `projTruncMatroid`. -/
theorem projTruncMatroid_def :
    projTruncMatroid F r t = (Matroid.projGeomMatroid F (Fin r → F)).truncation t := by
  unfold projTruncMatroid; rfl

/-- The ground set of `projTruncMatroid F r t` is `Set.univ`. -/
@[simp]
theorem projTruncMatroid_ground : (projTruncMatroid F r t).E = Set.univ := by
  rw [projTruncMatroid_def, Matroid.truncation_ground, Matroid.projGeomMatroid_ground]

/-- A subset `I` is independent in `projTruncMatroid F r t` iff its representative vectors are
linearly independent over `F` and `I.encard ≤ t`. -/
@[simp]
theorem projTruncMatroid_indep_iff {I : Set (ℙ F (Fin r → F))} :
    (projTruncMatroid F r t).Indep I ↔
      LinearIndependent F (fun x : I ↦ x.1.rep) ∧ I.encard ≤ t := by
  rw [projTruncMatroid_def, Matroid.truncation_indep_iff, Matroid.projGeomMatroid_indep_iff]

/-- Every `projTruncMatroid F r t` has finite rank. -/
instance instRankFiniteProjTruncMatroid : (projTruncMatroid F r t).RankFinite := by
  rw [projTruncMatroid_def]
  infer_instance

/-- Over a finite field `F`, `projTruncMatroid F r t` is a finite matroid. -/
instance instFiniteProjTruncMatroid [Finite F] : (projTruncMatroid F r t).Finite := by
  rw [projTruncMatroid_def]
  infer_instance

/-- The basis-generating polynomial $g_{r,t}$ of `projTruncMatroid F r t` over $\mathbb{R}$. -/
def projTruncBasisPoly : MvPolynomial (ℙ F (Fin r → F)) ℝ :=
  (projTruncMatroid F r t).basisGenPoly ℝ

/-- Definitional unfolding of `projTruncBasisPoly`. -/
theorem projTruncBasisPoly_def :
    projTruncBasisPoly F r t = (projTruncMatroid F r t).basisGenPoly ℝ := by
  unfold projTruncBasisPoly; rfl

variable {F r t}

/-- For `t ≤ r`, `(projTruncMatroid F r t).eRank = t`. -/
theorem projTruncMatroid_eRank (htr : t ≤ r) :
    (projTruncMatroid F r t).eRank = t := by
  rw [projTruncMatroid_def, Matroid.truncation_eRank_eq, Matroid.projGeomMatroid_eRank_eq_finrank,
    Module.finrank_fin_fun]
  exact min_eq_right (Nat.cast_le.mpr htr)

/-- For `t ≤ r`, `(projTruncMatroid F r t).rank = t`. -/
theorem projTruncMatroid_rank (htr : t ≤ r) :
    (projTruncMatroid F r t).rank = t := by
  rw [projTruncMatroid_def, Matroid.truncation_rank_eq, Matroid.projGeomMatroid_rank_eq_finrank,
    Module.finrank_fin_fun]
  exact min_eq_right htr

/-- For `t ≤ r`, `B` is a base of `projTruncMatroid F r t` iff `B.ncard = t` and its
representative vectors are linearly independent over `F`. -/
theorem projTruncMatroid_isBase_iff (htr : t ≤ r) {B : Set (ℙ F (Fin r → F))} :
    (projTruncMatroid F r t).IsBase B ↔
      B.ncard = t ∧ LinearIndependent F (fun x : B ↦ x.1.rep) := by
  constructor
  · intro hB
    have hind := (projTruncMatroid_indep_iff F r t).mp hB.indep
    exact ⟨hB.ncard_eq_rank.trans (projTruncMatroid_rank htr), hind.1⟩
  · rintro ⟨hcard, hli⟩
    have hpg : (Matroid.projGeomMatroid F (Fin r → F)).Indep B :=
      Matroid.projGeomMatroid_indep_iff.mpr hli
    have hBfin : B.Finite := hpg.finite
    have henc : B.encard = (t : ℕ∞) := by rw [← hBfin.cast_ncard_eq, hcard]
    have hind : (projTruncMatroid F r t).Indep B :=
      (projTruncMatroid_indep_iff F r t).mpr ⟨hli, henc.le⟩
    refine hind.isBase_of_eRk_ge hBfin ?_
    rw [projTruncMatroid_eRank htr, hind.eRk_eq_encard, henc]

private lemma isBase_range_of_linearIndependent (htr : t ≤ r) {p : Fin t → ℙ F (Fin r → F)}
    (hp : LinearIndependent F (fun i ↦ (p i).rep)) :
    (projTruncMatroid F r t).IsBase (Set.range p) := by
  have hp_inj : Function.Injective p :=
    fun i j h ↦ hp.injective (congrArg Projectivization.rep h)
  have hcard : (Set.range p).ncard = t :=
    (Set.ncard_range_of_injective hp_inj).trans (Nat.card_fin t)
  let ep : Fin t ≃ Set.range p := Equiv.ofInjective p hp_inj
  have hli : LinearIndependent F (fun x : Set.range p ↦ x.1.rep) := by
    have hcomp := hp.comp ep.symm ep.symm.injective
    convert hcomp using 2 with x
    exact (congrArg Projectivization.rep (Equiv.apply_ofInjective_symm hp_inj x)).symm
  exact (projTruncMatroid_isBase_iff htr).mpr ⟨hcard, hli⟩

private lemma exists_base_projTruncMatroid (htr : t ≤ r) :
    ∃ B : Set (ℙ F (Fin r → F)), (projTruncMatroid F r t).IsBase B := by
  let b := Pi.basisFun F (Fin r)
  let v₀ : Fin t → (Fin r → F) := fun i ↦ b (Fin.castLE htr i)
  have hv₀_li : LinearIndependent F v₀ :=
    b.linearIndependent.comp (Fin.castLE htr) (Fin.castLE_injective htr)
  have hv₀_ne : ∀ i : Fin t, v₀ i ≠ 0 := hv₀_li.ne_zero
  let p₀ : Fin t → ℙ F (Fin r → F) := fun i ↦ Projectivization.mk F (v₀ i) (hv₀_ne i)
  have hrep : ∀ i : Fin t, ∃ c : Fˣ, c • v₀ i = (p₀ i).rep :=
    fun i ↦ Projectivization.exists_smul_eq_mk_rep F (v₀ i) (hv₀_ne i)
  choose c hc using hrep
  have hrep_eq : (fun i : Fin t ↦ (p₀ i).rep) = fun i ↦ c i • v₀ i :=
    funext fun i ↦ (hc i).symm
  have hp₀_li : LinearIndependent F (fun i : Fin t ↦ (p₀ i).rep) := by
    rw [hrep_eq]
    exact hv₀_li.units_smul c
  exact ⟨Set.range p₀, isBase_range_of_linearIndependent htr hp₀_li⟩

/-- For finite `F` and `t ≤ r`, `projTruncBasisPoly F r t` is homogeneous of degree `t`. -/
theorem projTruncBasisPoly_isHomogeneous [Finite F] (htr : t ≤ r) :
    (projTruncBasisPoly F r t).IsHomogeneous t := by
  rw [projTruncBasisPoly_def]
  have h := Matroid.basisGenPoly_isHomogeneous (R := ℝ) (projTruncMatroid F r t)
  rwa [projTruncMatroid_rank (F := F) htr] at h

/-- For finite projective space and `t ≤ r`, `projTruncBasisPoly F r t` is Lorentzian of
degree `t`. -/
theorem projTruncBasisPoly_isLorentzian (htr : t ≤ r) [Fintype (ℙ F (Fin r → F))] :
    (projTruncBasisPoly F r t).IsLorentzian t := by
  rw [projTruncBasisPoly_def]
  have h := Matroid.isLorentzian_basisGenPoly (K := ℝ) (projTruncMatroid F r t)
  rwa [projTruncMatroid_rank (F := F) htr] at h

/-- For finite `F` and `t ≤ r`, `projTruncBasisPoly F r t` evaluates to a positive real at the
all-ones vector. -/
theorem projTruncBasisPoly_eval_one_pos [Finite F] (htr : t ≤ r) :
    0 < MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (projTruncBasisPoly F r t) := by
  rw [projTruncBasisPoly_def]
  change 0 < MvPolynomial.eval (1 : ℙ F (Fin r → F) → ℝ) ((projTruncMatroid F r t).basisGenPoly ℝ)
  rw [Matroid.eval_one_basisGenPoly]
  obtain ⟨B₀, hB₀⟩ := exists_base_projTruncMatroid (F := F) htr
  have hfin : {B : Set (ℙ F (Fin r → F)) | (projTruncMatroid F r t).IsBase B}.Finite :=
    (projTruncMatroid F r t).ground_finite.finite_subsets.subset fun _ hB ↦ hB.subset_ground
  exact Nat.cast_pos.mpr ((Set.ncard_pos hfin).mpr ⟨B₀, hB₀⟩)

/-- For finite `F` and `t ≤ r`, `projTruncBasisPoly F r t` is nonzero. -/
theorem projTruncBasisPoly_ne_zero [Finite F] (htr : t ≤ r) :
    projTruncBasisPoly F r t ≠ 0 := by
  intro h0
  have hpos := projTruncBasisPoly_eval_one_pos (F := F) htr
  rw [h0, map_zero] at hpos
  exact lt_irrefl _ hpos

/-- For finite `F` and `t ≤ r`, $\log g_{r,t}$ is concave on the positive orthant. -/
theorem projTruncBasisPoly_concaveOn_log_eval [Finite F] (htr : t ≤ r) :
    ConcaveOn ℝ (Set.pi Set.univ fun _ ↦ Set.Ioi (0 : ℝ))
      (fun z ↦ Real.log (MvPolynomial.eval z (projTruncBasisPoly F r t))) := by
  let _ := Fintype.ofFinite (ℙ F (Fin r → F))
  exact (projTruncBasisPoly_isLorentzian htr).concaveOn_log_eval (projTruncBasisPoly_ne_zero htr)

end ProjTruncMatroid

section BasisCount

private def linearIndependent_equiv_proj_prod_units (F : Type*) [Field F] (r t : ℕ) :
    { s : Fin t → (Fin r → F) // LinearIndependent F s } ≃
      { p : Fin t → ℙ F (Fin r → F) // LinearIndependent F (fun i ↦ (p i).rep) } ×
        (Fin t → Fˣ) := by
  classical
  let toP : { s : Fin t → (Fin r → F) // LinearIndependent F s } →
      (Fin t → ℙ F (Fin r → F)) :=
    fun s i ↦ Projectivization.mk F (s.1 i) (s.2.ne_zero i)
  let cRep : ∀ s : { s : Fin t → (Fin r → F) // LinearIndependent F s }, Fin t → Fˣ :=
    fun s i ↦ (Projectivization.exists_smul_eq_mk_rep F (s.1 i) (s.2.ne_zero i)).choose
  have hcRep : ∀ s i, cRep s i • s.1 i = (toP s i).rep :=
    fun s i ↦ (Projectivization.exists_smul_eq_mk_rep F (s.1 i) (s.2.ne_zero i)).choose_spec
  refine
    { toFun := fun s ↦ ⟨⟨toP s, ?_⟩, fun i ↦ (cRep s i)⁻¹⟩
      invFun := fun pc ↦ ⟨fun i ↦ pc.2 i • (pc.1.1 i).rep, pc.1.2.units_smul pc.2⟩
      left_inv := fun s ↦ Subtype.ext (funext fun i ↦ by simp [← hcRep s i])
      right_inv := fun ⟨p, c⟩ ↦ ?_ }
  · have hrep : (fun i ↦ (toP s i).rep) = fun i ↦ cRep s i • s.1 i :=
      funext fun i ↦ (hcRep s i).symm
    rw [hrep]
    exact s.2.units_smul (cRep s)
  · let s : { s : Fin t → (Fin r → F) // LinearIndependent F s } :=
      ⟨fun i ↦ c i • (p.1 i).rep, p.2.units_smul c⟩
    have hp_eq : toP s = p.1 := funext fun i ↦ by
      change Projectivization.mk F (c i • (p.1 i).rep) _ = p.1 i
      conv_rhs => rw [← (p.1 i).mk_rep]
      exact (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨(c i : F), rfl⟩
    have hc_eq : (fun i ↦ (cRep s i)⁻¹) = c := funext fun i ↦ by
      have h1 : (cRep s i)⁻¹ • (toP s i).rep = s.1 i := by rw [← hcRep s i, inv_smul_smul]
      have h2 : (cRep s i)⁻¹ • (p.1 i).rep = c i • (p.1 i).rep := by simpa [hp_eq, s] using h1
      have h3 : ((((cRep s i)⁻¹ : Fˣ) : F) - (c i : F)) • (p.1 i).rep = 0 := by
        rw [sub_smul, ← Units.smul_def, ← Units.smul_def, h2, sub_self]
      have h4 : (((cRep s i)⁻¹ : Fˣ) : F) - (c i : F) = 0 :=
        (smul_eq_zero.mp h3).resolve_right (p.1 i).rep_ne_zero
      exact Units.ext (sub_eq_zero.mp h4)
    exact Prod.ext (Subtype.ext hp_eq) hc_eq

private def bases_prod_perm_equiv_linearIndependent (F : Type*) [Field F] {r t : ℕ}
    (htr : t ≤ r) :
    { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } × Equiv.Perm (Fin t) ≃
      { p : Fin t → ℙ F (Fin r → F) // LinearIndependent F (fun i ↦ (p i).rep) } := by
  classical
  let eB : ∀ B : { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B },
      Fin t ≃ B.1 := fun B ↦ by
    have hfin : B.1.Finite := B.2.finite
    let _ : Fintype B.1 := hfin.fintype
    have hcard : Fintype.card B.1 = t := by
      rw [← hfin.card_toFinset, ← Set.ncard_eq_toFinset_card B.1 hfin,
        B.2.ncard_eq_rank, projTruncMatroid_rank htr]
    exact (Fintype.equivFinOfCardEq hcard).symm
  let rangeMap :
      { p : Fin t → ℙ F (Fin r → F) // LinearIndependent F (fun i ↦ (p i).rep) } →
      { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } :=
    fun p ↦ ⟨Set.range p.1, isBase_range_of_linearIndependent htr p.2⟩
  let fibEquiv : ∀ B, Equiv.Perm (Fin t) ≃ { p // rangeMap p = B } := fun B ↦
    { toFun := fun σ ↦
        ⟨⟨fun i ↦ (eB B (σ i)).1,
          (((projTruncMatroid_isBase_iff htr).mp B.2).2).comp
            (fun i ↦ eB B (σ i)) ((eB B).injective.comp σ.injective)⟩,
          Subtype.ext (Set.ext fun x ↦ ⟨fun ⟨i, hi⟩ ↦ hi ▸ (eB B (σ i)).2,
            fun hx ↦ ⟨σ.symm ((eB B).symm ⟨x, hx⟩), by simp⟩⟩)⟩
      invFun := fun ⟨p, hp⟩ ↦
        have hrange : Set.range p.1 = B.1 := congrArg Subtype.val hp
        have hp_inj : Function.Injective p.1 :=
          fun i j h ↦ p.2.injective (congrArg Projectivization.rep h)
        let ep : Fin t ≃ B.1 :=
          { toFun := fun i ↦ ⟨p.1 i, hrange ▸ Set.mem_range_self i⟩
            invFun := fun b ↦ (Equiv.ofInjective p.1 hp_inj).symm ⟨b.1, hrange.symm ▸ b.2⟩
            left_inv := fun i ↦ by
              dsimp only
              exact Equiv.ofInjective_symm_apply hp_inj i
            right_inv := fun b ↦ Subtype.ext
              (Equiv.apply_ofInjective_symm hp_inj ⟨b.1, hrange.symm ▸ b.2⟩) }
        ep.trans (eB B).symm
      left_inv := fun σ ↦ Equiv.ext fun i ↦ by
        apply (eB B).injective
        apply Subtype.ext
        simp
      right_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        dsimp
        simp)) }
  exact (Equiv.sigmaEquivProd _ _).symm.trans
    ((Equiv.sigmaCongrRight fibEquiv).trans (Equiv.sigmaFiberEquiv rangeMap))

/-- Basis count for $M_{r,t}$: for $t \le r$ over $\mathbb{F}_q$,
$t! \, g_{r,t}(\mathbf{1}) = \prod_{i=0}^{t-1} \frac{q^r - q^i}{q - 1}$. -/
theorem factorial_mul_eval_one_projTruncBasisPoly (F : Type*) [Field F] [Fintype F]
    {r t : ℕ} (htr : t ≤ r) :
    (t.factorial : ℝ) * MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (projTruncBasisPoly F r t) =
      ∏ i ∈ Finset.range t,
        (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) - 1)) := by
  classical
  have hcard_li : Nat.card { s : Fin t → (Fin r → F) // LinearIndependent F s } =
      ∏ i : Fin t, (Fintype.card F ^ r - Fintype.card F ^ i.val) := by
    have hr' : t ≤ Module.finrank F (Fin r → F) := by rw [Module.finrank_fin_fun]; exact htr
    simpa [Module.finrank_fin_fun] using card_linearIndependent (K := F) (V := Fin r → F) hr'
  have h1 : Nat.card { s : Fin t → (Fin r → F) // LinearIndependent F s } =
      Nat.card { p : Fin t → ℙ F (Fin r → F) // LinearIndependent F (fun i ↦ (p i).rep) } *
        (Fintype.card F - 1) ^ t := by
    rw [Nat.card_congr (linearIndependent_equiv_proj_prod_units F r t), Nat.card_prod,
      Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units]
  have h2 : Nat.card { p : Fin t → ℙ F (Fin r → F) // LinearIndependent F (fun i ↦ (p i).rep) } =
      Nat.card { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } *
        t.factorial := by
    rw [← Nat.card_congr (bases_prod_perm_equiv_linearIndependent F htr), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Equiv.Perm (Fin t)), Fintype.card_perm, Fintype.card_fin]
  have hbases_card :
      (Nat.card { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } : ℝ) =
        MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (projTruncBasisPoly F r t) := by
    rw [projTruncBasisPoly_def]
    change _ = MvPolynomial.eval (1 : ℙ F (Fin r → F) → ℝ) ((projTruncMatroid F r t).basisGenPoly ℝ)
    rw [Matroid.eval_one_basisGenPoly]
    have hfin : {B : Set (ℙ F (Fin r → F)) | (projTruncMatroid F r t).IsBase B}.Finite :=
      (projTruncMatroid F r t).ground_finite.finite_subsets.subset fun _ hB ↦ hB.subset_ground
    let _ : Fintype {B : Set (ℙ F (Fin r → F)) | (projTruncMatroid F r t).IsBase B} :=
      hfin.fintype
    have eB : { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } ≃
        hfin.toFinset :=
      { toFun := fun B ↦ ⟨B.1, hfin.mem_toFinset.mpr B.2⟩
        invFun := fun B ↦ ⟨B.1, hfin.mem_toFinset.mp B.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eB, Nat.card_eq_fintype_card, Fintype.card_coe,
      Set.ncard_eq_toFinset_card _ hfin]
  have hnat : Nat.card { B : Set (ℙ F (Fin r → F)) // (projTruncMatroid F r t).IsBase B } *
      t.factorial * (Fintype.card F - 1) ^ t =
      ∏ i : Fin t, (Fintype.card F ^ r - Fintype.card F ^ i.val) := by
    rw [← h2, ← h1, hcard_li]
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hq_sub_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card F := by exact_mod_cast hq_gt
    linarith
  have hpow_ne : ((Fintype.card F : ℝ) - 1) ^ t ≠ 0 := pow_ne_zero t hq_sub_ne
  rw [Nat.cast_mul, Nat.cast_mul, hbases_card, Nat.cast_pow, Nat.cast_sub hq1,
    Nat.cast_one] at hreal
  have hrhs : (↑(∏ i : Fin t, (Fintype.card F ^ r - Fintype.card F ^ i.val)) : ℝ) =
      ∏ i ∈ Finset.range t, ((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) := by
    rw [Nat.cast_prod,
      Fin.prod_univ_eq_prod_range (fun k ↦ (↑(Fintype.card F ^ r - Fintype.card F ^ k) : ℝ))]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ r := (Finset.mem_range.mp hi).le.trans htr
    rw [Nat.cast_sub (Nat.pow_le_pow_right hq1 hi_le), Nat.cast_pow, Nat.cast_pow]
  rw [hrhs] at hreal
  have hprod_div :
      (∏ i ∈ Finset.range t,
          (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
            ((Fintype.card F : ℝ) - 1))) * ((Fintype.card F : ℝ) - 1) ^ t =
        ∏ i ∈ Finset.range t, ((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_mul_cancel₀ _ hpow_ne]
  refine mul_right_cancel₀ hpow_ne ?_
  calc
    (t.factorial : ℝ) * MvPolynomial.eval (fun _ ↦ 1) (projTruncBasisPoly F r t) *
        ((Fintype.card F : ℝ) - 1) ^ t
      = MvPolynomial.eval (fun _ ↦ 1) (projTruncBasisPoly F r t) * (t.factorial : ℝ) *
          ((Fintype.card F : ℝ) - 1) ^ t := by ring
    _ = ∏ i ∈ Finset.range t, ((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) := hreal
    _ = (∏ i ∈ Finset.range t,
          (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
            ((Fintype.card F : ℝ) - 1))) * ((Fintype.card F : ℝ) - 1) ^ t := hprod_div.symm

/-- Closed-form basis count for $M_{r,t}$: for $t \le r$ over $\mathbb{F}_q$,
$g_{r,t}(\mathbf{1}) = \frac{1}{t!} \prod_{i=0}^{t-1} \frac{q^r - q^i}{q - 1}$. -/
theorem eval_one_projTruncBasisPoly_eq (F : Type*) [Field F] [Fintype F]
    {r t : ℕ} (htr : t ≤ r) :
    MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (projTruncBasisPoly F r t) =
      (∏ i ∈ Finset.range t,
        (((Fintype.card F : ℝ) ^ r - (Fintype.card F : ℝ) ^ i) /
          ((Fintype.card F : ℝ) - 1))) / (t.factorial : ℝ) := by
  have hfac : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
  exact eq_div_of_mul_eq hfac
    ((mul_comm _ _).trans (factorial_mul_eval_one_projTruncBasisPoly F htr))

end BasisCount

section GLAction

private lemma mulVecLin_gl_injective {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) :
    Function.Injective (Matrix.mulVecLin (g : Matrix (Fin r) (Fin r) F)) := by
  rw [← Matrix.GeneralLinearGroup.coe_toLin]
  exact (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective

/-- Projective action of $\mathrm{GL}_r(F)$ on $\mathbb{P}_F(F^r)$. -/
def projGLAction {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) :
    ℙ F (Fin r → F) ≃ ℙ F (Fin r → F) where
  toFun := Projectivization.map (Matrix.mulVecLin (g : Matrix (Fin r) (Fin r) F))
    (mulVecLin_gl_injective g)
  invFun := Projectivization.map (Matrix.mulVecLin (g⁻¹ : GL (Fin r) F))
    (mulVecLin_gl_injective g⁻¹)
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    simp only [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    simp only [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    rw [one_smul, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]

/-- Definitional unfolding of `projGLAction`. -/
theorem projGLAction_apply {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F)
    (p : ℙ F (Fin r → F)) :
    projGLAction g p = Projectivization.map (Matrix.mulVecLin (g : Matrix (Fin r) (Fin r) F))
      (by rw [← Matrix.GeneralLinearGroup.coe_toLin]
          exact (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv.injective) p := by
  unfold projGLAction
  rfl

/-- Action of `projGLAction g` on a projective point `Projectivization.mk F v hv`. -/
@[simp]
theorem projGLAction_mk {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) (v : Fin r → F)
    (hv : v ≠ 0) :
    projGLAction g (Projectivization.mk F v hv) =
      Projectivization.mk F ((g : Matrix (Fin r) (Fin r) F).mulVec v)
        (fun h ↦ hv (by
          have h0 := congrArg ((g⁻¹ : GL (Fin r) F) : Matrix (Fin r) (Fin r) F).mulVec h
          rwa [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h0)) := by
  unfold projGLAction
  rfl

/-- The inverse of `projGLAction g` is `projGLAction g⁻¹`. -/
@[simp]
theorem projGLAction_symm {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F) :
    (projGLAction g).symm = projGLAction g⁻¹ :=
  Equiv.ext fun _ ↦ by unfold projGLAction; rfl

/-- The identity matrix acts trivially on $\mathbb{P}_F(F^r)$. -/
@[simp]
theorem projGLAction_one {F : Type*} [Field F] {r : ℕ} :
    projGLAction (1 : GL (Fin r) F) = Equiv.refl (ℙ F (Fin r → F)) := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  simp only [projGLAction_mk, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec,
    Equiv.refl_apply]

/-- Multiplication in $\mathrm{GL}_r(F)$ corresponds to composition of projective actions. -/
@[simp]
theorem projGLAction_mul {F : Type*} [Field F] {r : ℕ} (g h : GL (Fin r) F)
    (p : ℙ F (Fin r → F)) :
    projGLAction (g * h) p = projGLAction g (projGLAction h p) := by
  induction p using Projectivization.ind with | h v hv =>
  simp only [projGLAction_mk, Matrix.GeneralLinearGroup.coe_mul, Matrix.mulVec_mulVec]

/-- Applying `projGLAction g` cancels `projGLAction g⁻¹`. -/
@[simp]
theorem projGLAction_inv_apply {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F)
    (p : ℙ F (Fin r → F)) :
    projGLAction g⁻¹ (projGLAction g p) = p :=
  (projGLAction g).left_inv p

/-- Applying `projGLAction g⁻¹` cancels `projGLAction g`. -/
@[simp]
theorem projGLAction_apply_inv {F : Type*} [Field F] {r : ℕ} (g : GL (Fin r) F)
    (p : ℙ F (Fin r → F)) :
    projGLAction g (projGLAction g⁻¹ p) = p :=
  (projGLAction g).right_inv p

/-- `projGLAction g` preserves independence in `projTruncMatroid F r t`. -/
theorem projGLAction_indep_image_iff {F : Type*} [Field F] {r t : ℕ} (g : GL (Fin r) F)
    {I : Set (ℙ F (Fin r → F))} :
    (projTruncMatroid F r t).Indep (projGLAction g '' I) ↔
      (projTruncMatroid F r t).Indep I := by
  classical
  simp only [projTruncMatroid_indep_iff, (projGLAction g).injective.encard_image I]
  refine and_congr_left fun _ ↦ ?_
  let eI : I ≃ ↑(projGLAction g '' I) :=
    Equiv.Set.image (projGLAction g) I (projGLAction g).injective
  rw [← linearIndependent_equiv eI]
  let φ : (Fin r → F) ≃ₗ[F] (Fin r → F) :=
    (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv
  have hmul (w : Fin r → F) : φ w = (g : Matrix (Fin r) (Fin r) F).mulVec w := by
    simp [φ]
  have hrep : ∀ x : I, ∃ c : Fˣ, c • φ x.1.rep = (projGLAction g x.1).rep := fun x ↦ by
    have hp : projGLAction g x.1 = Projectivization.mk F (φ x.1.rep)
        (map_zero φ ▸ φ.injective.ne x.1.rep_ne_zero) := by
      conv_lhs => rw [← x.1.mk_rep]
      rw [projGLAction_mk]
      simp_rw [hmul]
    obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F (φ x.1.rep)
      (map_zero φ ▸ φ.injective.ne x.1.rep_ne_zero)
    exact ⟨c, hc.trans (by rw [hp])⟩
  choose c hc using hrep
  have heq : (fun y : ↑(projGLAction g '' I) ↦ y.1.rep) ∘ eI =
      fun x : I ↦ c x • φ x.1.rep := funext fun x ↦ (hc x).symm
  rw [heq]
  constructor
  · intro h
    have h' := h.units_smul (fun x ↦ (c x)⁻¹)
    have hφ : (fun x : I ↦ (c x)⁻¹ • (c x • φ x.1.rep)) = fun x : I ↦ φ x.1.rep :=
      funext fun x ↦ inv_smul_smul (c x) (φ x.1.rep)
    change LinearIndependent F (fun x : I ↦ (c x)⁻¹ • (c x • φ x.1.rep)) at h'
    rw [hφ] at h'
    exact (φ.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr φ.injective)).mp h'
  · intro h
    have hφ : LinearIndependent F (fun x : I ↦ φ x.1.rep) :=
      (φ.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr φ.injective)).mpr h
    exact hφ.units_smul c

/-- `projGLAction g` preserves bases of `projTruncMatroid F r t`. -/
theorem projGLAction_isBase_image_iff {F : Type*} [Field F] {r t : ℕ} (g : GL (Fin r) F)
    {B : Set (ℙ F (Fin r → F))} :
    (projTruncMatroid F r t).IsBase (projGLAction g '' B) ↔
      (projTruncMatroid F r t).IsBase B := by
  simp only [Matroid.isBase_iff_maximal_indep, Maximal, projGLAction_indep_image_iff]
  refine and_congr_right fun _ ↦ ⟨fun h J hJ hBJ ↦ ?_, fun h J hJ hgJ ↦ ?_⟩
  · have h' := h ((projGLAction_indep_image_iff g).mpr hJ) (Set.image_mono hBJ)
    exact (Set.image_subset_image_iff (projGLAction g).injective).mp h'
  · have hJ' : (projTruncMatroid F r t).Indep (projGLAction g⁻¹ '' J) :=
      (projGLAction_indep_image_iff g⁻¹).mpr hJ
    have hsub : B ⊆ projGLAction g⁻¹ '' J := fun x hx ↦
      ⟨projGLAction g x, hgJ ⟨x, hx, rfl⟩, projGLAction_inv_apply g x⟩
    have h' := h hJ' hsub
    intro y hy
    exact ⟨projGLAction g⁻¹ y, h' ⟨y, hy, rfl⟩, projGLAction_apply_inv g y⟩

/-- Evaluating `projTruncBasisPoly F r t` is invariant under the projective $\mathrm{GL}_r(F)$
action. -/
theorem projTruncBasisPoly_eval_projGLAction {F : Type*} [Field F] [Finite F] {r t : ℕ}
    (g : GL (Fin r) F) (x : ℙ F (Fin r → F) → ℝ) :
    MvPolynomial.eval (fun p ↦ x (projGLAction g⁻¹ p)) (projTruncBasisPoly F r t) =
      MvPolynomial.eval x (projTruncBasisPoly F r t) := by
  classical
  let M := projTruncMatroid F r t
  have hfin : {B : Set (ℙ F (Fin r → F)) | M.IsBase B}.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hB ↦ hB.subset_ground
  have := hfin.to_subtype
  let _ := Fintype.ofFinite {B : Set (ℙ F (Fin r → F)) // M.IsBase B}
  rw [projTruncBasisPoly_def, Matroid.basisGenPoly_def, finsum_eq_sum_of_fintype,
    map_sum, map_sum]
  let eB : {B : Set (ℙ F (Fin r → F)) // M.IsBase B} ≃
      {B : Set (ℙ F (Fin r → F)) // M.IsBase B} :=
    { toFun := fun B ↦ ⟨projGLAction g '' B.1, (projGLAction_isBase_image_iff g).mpr B.2⟩
      invFun := fun B ↦ ⟨projGLAction g⁻¹ '' B.1, (projGLAction_isBase_image_iff g⁻¹).mpr B.2⟩
      left_inv := fun B ↦ Subtype.ext (by
        ext p
        simp only [Set.mem_image, exists_exists_and_eq_and, projGLAction_inv_apply,
          exists_eq_right])
      right_inv := fun B ↦ Subtype.ext (by
        ext p
        simp only [Set.mem_image, exists_exists_and_eq_and, projGLAction_apply_inv,
          exists_eq_right]) }
  refine (Fintype.sum_equiv eB _ _ fun B ↦ ?_).symm
  have hB_fin : B.1.Finite := B.2.finite
  have heB_fin : (eB B).1.Finite := (eB B).2.finite
  rw [finprod_mem_eq_finite_toFinset_prod _ hB_fin,
    finprod_mem_eq_finite_toFinset_prod _ heB_fin, map_prod, map_prod]
  let _ : Fintype B.1 := hB_fin.fintype
  let _ : Fintype (eB B).1 := heB_fin.fintype
  change ∏ e ∈ hB_fin.toFinset, MvPolynomial.eval x (MvPolynomial.X e) =
    ∏ e ∈ heB_fin.toFinset, MvPolynomial.eval (fun p ↦ x (projGLAction g⁻¹ p)) (MvPolynomial.X e)
  have htf_eq : heB_fin.toFinset = hB_fin.toFinset.image (projGLAction g) := by
    ext p
    simp only [Set.Finite.mem_toFinset, Finset.mem_image, eB]
    tauto
  rw [htf_eq, Finset.prod_image (fun a _ b _ hab ↦ (projGLAction g).injective hab)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp

/-- Transitivity of `projGLAction` on $\mathbb{P}_F(F^r)$. -/
theorem projGLAction_transitive {F : Type*} [Field F] {r : ℕ} (p q : ℙ F (Fin r → F)) :
    ∃ g : GL (Fin r) F, projGLAction g p = q := by
  classical
  let u := p.rep
  let v := q.rep
  have hu_li : LinearIndepOn F id ({u} : Set (Fin r → F)) :=
    LinearIndepOn.singleton p.rep_ne_zero
  have hv_li : LinearIndepOn F id ({v} : Set (Fin r → F)) :=
    LinearIndepOn.singleton q.rep_ne_zero
  let bu := Module.Basis.extend hu_li
  let bv := Module.Basis.extend hv_li
  let _ : Fintype (hu_li.extend (Set.subset_univ {u})) := FiniteDimensional.fintypeBasisIndex bu
  let _ : Fintype (hv_li.extend (Set.subset_univ {v})) := FiniteDimensional.fintypeBasisIndex bv
  let u₀ : hu_li.extend (Set.subset_univ {u}) :=
    ⟨u, hu_li.subset_extend (Set.subset_univ {u}) (Set.mem_singleton u)⟩
  let v₀ : hv_li.extend (Set.subset_univ {v}) :=
    ⟨v, hv_li.subset_extend (Set.subset_univ {v}) (Set.mem_singleton v)⟩
  have hcard : Fintype.card { x : hu_li.extend (Set.subset_univ {u}) // x ≠ u₀ } =
      Fintype.card { y : hv_li.extend (Set.subset_univ {v}) // y ≠ v₀ } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_subtype_eq,
      ← Module.finrank_eq_card_basis bu, ← Module.finrank_eq_card_basis bv]
  let e' := Fintype.equivOfCardEq hcard
  let e : hu_li.extend (Set.subset_univ {u}) ≃ hv_li.extend (Set.subset_univ {v}) :=
    { toFun := fun x ↦ if hx : x = u₀ then v₀ else (e' ⟨x, hx⟩).1
      invFun := fun y ↦ if hy : y = v₀ then u₀ else (e'.symm ⟨y, hy⟩).1
      left_inv := fun x ↦ by
        by_cases hx : x = u₀
        · simp [hx]
        · simp [hx, (e' ⟨x, hx⟩).2]
      right_inv := fun y ↦ by
        by_cases hy : y = v₀
        · simp [hy]
        · simp [hy, (e'.symm ⟨y, hy⟩).2] }
  let T : (Fin r → F) ≃ₗ[F] (Fin r → F) := bu.equiv bv e
  have hTuv : T u = v := by
    have hbu : bu u₀ = u := Module.Basis.extend_apply_self hu_li u₀
    have hbv : bv v₀ = v := Module.Basis.extend_apply_self hv_li v₀
    calc
      T u = T (bu u₀) := congrArg T hbu.symm
      _ = bv (e u₀) := bu.equiv_apply u₀ bv e
      _ = bv v₀ := by simp [e]
      _ = v := hbv
  let g : GL (Fin r) F :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv T)
  refine ⟨g, ?_⟩
  have hmul : (g : Matrix (Fin r) (Fin r) F).mulVec u = v := by
    have hlin : Matrix.mulVecLin (g : Matrix (Fin r) (Fin r) F) =
        (LinearMap.GeneralLinearGroup.ofLinearEquiv T : (Fin r → F) →ₗ[F] (Fin r → F)) := by
      rw [← Matrix.GeneralLinearGroup.coe_toLin]
      simp [g]
    have h1 := LinearMap.congr_fun hlin u
    simpa [Matrix.mulVecLin_apply] using h1.trans hTuv
  conv_lhs => rw [← p.mk_rep]
  rw [projGLAction_mk]
  conv_rhs => rw [← q.mk_rep]
  refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  exact hmul.symm

/-- Orbit average of `x : ℙ F (Fin r → F) → ℝ` under `GL (Fin r) F`. -/
def glOrbitAvg {F : Type*} [Field F] [Fintype F] {r : ℕ} (x : ℙ F (Fin r → F) → ℝ) :
    ℙ F (Fin r → F) → ℝ :=
  let _ := Classical.decEq F
  fun p ↦ (Fintype.card (GL (Fin r) F) : ℝ)⁻¹ * ∑ g : GL (Fin r) F, x (projGLAction g⁻¹ p)

/-- Definitional unfolding of `glOrbitAvg`. -/
theorem glOrbitAvg_def {F : Type*} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (x : ℙ F (Fin r → F) → ℝ) (p : ℙ F (Fin r → F)) :
    glOrbitAvg x p =
      (Fintype.card (GL (Fin r) F) : ℝ)⁻¹ * ∑ g : GL (Fin r) F, x (projGLAction g⁻¹ p) := by
  unfold glOrbitAvg
  convert rfl

/-- `glOrbitAvg x` is invariant under `projGLAction`. -/
theorem glOrbitAvg_projGLAction {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (x : ℙ F (Fin r → F) → ℝ) (h : GL (Fin r) F) (p : ℙ F (Fin r → F)) :
    glOrbitAvg x (projGLAction h p) = glOrbitAvg x p := by
  classical
  rw [glOrbitAvg_def, glOrbitAvg_def]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft h⁻¹) _ _ fun g ↦ ?_
  simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_inv, projGLAction_mul]

/-- `glOrbitAvg x` is constant on $\mathbb{P}_F(F^r)$, equal to the uniform average of `x`. -/
theorem glOrbitAvg_const {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (x : ℙ F (Fin r → F) → ℝ) (p : ℙ F (Fin r → F)) [Fintype (ℙ F (Fin r → F))] :
    glOrbitAvg x p = (∑ q : ℙ F (Fin r → F), x q) / (Fintype.card (ℙ F (Fin r → F)) : ℝ) := by
  classical
  have hconst : ∀ q : ℙ F (Fin r → F), glOrbitAvg x q = glOrbitAvg x p := fun q ↦ by
    obtain ⟨h, rfl⟩ := projGLAction_transitive p q
    exact glOrbitAvg_projGLAction x h p
  have hsum_avg : ∑ q : ℙ F (Fin r → F), glOrbitAvg x q = ∑ q : ℙ F (Fin r → F), x q := by
    simp_rw [glOrbitAvg_def, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ g : GL (Fin r) F,
        ∑ q : ℙ F (Fin r → F), x (projGLAction g⁻¹ q) = ∑ q : ℙ F (Fin r → F), x q :=
      fun g ↦ Fintype.sum_equiv (projGLAction g⁻¹) _ _ fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hne : (Fintype.card (GL (Fin r) F) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hsum_eq : (Fintype.card (ℙ F (Fin r → F)) : ℝ) * glOrbitAvg x p =
      ∑ q : ℙ F (Fin r → F), x q := by
    calc
      (Fintype.card (ℙ F (Fin r → F)) : ℝ) * glOrbitAvg x p
        = ∑ _q : ℙ F (Fin r → F), glOrbitAvg x p := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∑ q : ℙ F (Fin r → F), glOrbitAvg x q :=
          Finset.sum_congr rfl fun q _ ↦ (hconst q).symm
      _ = ∑ q : ℙ F (Fin r → F), x q := hsum_avg
  have hP_ne : (Fintype.card (ℙ F (Fin r → F)) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨p⟩).ne'
  exact eq_div_of_mul_eq hP_ne ((mul_comm _ _).trans hsum_eq)

end GLAction

section MainOptimization

/-- **Main Optimization Theorem (Section 6)**: for $1 \le t \le r$ and any nonnegative vector
$m : \mathbb{P}_F(F^r) \to \mathbb{R}_{\ge 0}$ with $\sum_p m(p) \le |\mathbb{P}_F(F^r)|$,
$g_{r,t}(m) \le g_{r,t}(\mathbf{1})$. -/
theorem projTruncBasisPoly_eval_le_one {F : Type*} [Field F] [Finite F] {r t : ℕ}
    (_ht1 : 1 ≤ t) (htr : t ≤ r) [Fintype (ℙ F (Fin r → F))]
    {m : ℙ F (Fin r → F) → ℝ} (hm : ∀ p, 0 ≤ m p)
    (hsum : ∑ p : ℙ F (Fin r → F), m p ≤ Fintype.card (ℙ F (Fin r → F))) :
    MvPolynomial.eval m (projTruncBasisPoly F r t) ≤
      MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (projTruncBasisPoly F r t) := by
  classical
  let _ := Fintype.ofFinite F
  let gPoly := projTruncBasisPoly F r t
  have hlor := projTruncBasisPoly_isLorentzian (F := F) htr
  have hne0 := projTruncBasisPoly_ne_zero (F := F) htr
  have hconc := projTruncBasisPoly_concaveOn_log_eval (F := F) htr
  have hm_avg_nonneg : ∀ p : ℙ F (Fin r → F), 0 ≤ glOrbitAvg m p := fun p ↦ by
    rw [glOrbitAvg_const]
    exact div_nonneg (Finset.sum_nonneg fun q _ ↦ hm q) (Nat.cast_nonneg _)
  have heps_ineq : ∀ ε : ℝ, 0 < ε →
      MvPolynomial.eval (fun p ↦ m p + ε) gPoly ≤
        MvPolynomial.eval (fun p ↦ glOrbitAvg m p + ε) gPoly := by
    intro ε hε
    let w : GL (Fin r) F → ℝ := fun _ ↦ (Fintype.card (GL (Fin r) F) : ℝ)⁻¹
    let pt : GL (Fin r) F → (ℙ F (Fin r → F) → ℝ) := fun g p ↦ m (projGLAction g⁻¹ p) + ε
    have hw_nn : ∀ g ∈ (Finset.univ : Finset (GL (Fin r) F)), 0 ≤ w g := fun _ _ ↦ by
      positivity
    have hGL_ne : (Fintype.card (GL (Fin r) F) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hw_sum : ∑ g : GL (Fin r) F, w g = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hGL_ne]
    have hpt_mem : ∀ g ∈ (Finset.univ : Finset (GL (Fin r) F)),
        pt g ∈ Set.pi Set.univ fun _ : ℙ F (Fin r → F) ↦ Set.Ioi (0 : ℝ) := fun g _ p _ ↦
      add_pos_of_nonneg_of_pos (hm _) hε
    have hjensen := hconc.le_map_sum hw_nn hw_sum hpt_mem
    have hpt_sum : ∑ g : GL (Fin r) F, w g • pt g = fun p ↦ glOrbitAvg m p + ε := by
      ext p
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w, pt, mul_add,
        Finset.sum_add_distrib, ← Finset.mul_sum, glOrbitAvg_def]
      congr 1
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hGL_ne]
    have hlhs : ∑ g : GL (Fin r) F, w g • Real.log (MvPolynomial.eval (pt g) gPoly) =
        Real.log (MvPolynomial.eval (fun p ↦ m p + ε) gPoly) := by
      have hev : ∀ g : GL (Fin r) F,
          MvPolynomial.eval (pt g) gPoly = MvPolynomial.eval (fun p ↦ m p + ε) gPoly :=
        fun g ↦ projTruncBasisPoly_eval_projGLAction g (fun p ↦ m p + ε)
      simp_rw [hev, smul_eq_mul, ← Finset.sum_mul, hw_sum, one_mul]
    rw [hpt_sum, hlhs] at hjensen
    have hpos1 : 0 < MvPolynomial.eval (fun p ↦ m p + ε) gPoly :=
      MvPolynomial.eval_pos_of_ne_zero hlor.coeff_nonneg hne0 fun p ↦
        add_pos_of_nonneg_of_pos (hm p) hε
    have hpos2 : 0 < MvPolynomial.eval (fun p ↦ glOrbitAvg m p + ε) gPoly :=
      MvPolynomial.eval_pos_of_ne_zero hlor.coeff_nonneg hne0 fun p ↦
        add_pos_of_nonneg_of_pos (hm_avg_nonneg p) hε
    have hexp := Real.exp_le_exp.mpr hjensen
    rwa [Real.exp_log hpos1, Real.exp_log hpos2] at hexp
  have hlim_le : MvPolynomial.eval m gPoly ≤ MvPolynomial.eval (glOrbitAvg m) gPoly := by
    let f₁ : ℝ → ℝ := fun ε ↦ MvPolynomial.eval (fun p ↦ m p + ε) gPoly
    let f₂ : ℝ → ℝ := fun ε ↦ MvPolynomial.eval (fun p ↦ glOrbitAvg m p + ε) gPoly
    have hf₁ : Continuous f₁ :=
      gPoly.continuous_eval.comp (continuous_pi fun _ ↦ continuous_const.add continuous_id)
    have hf₂ : Continuous f₂ :=
      gPoly.continuous_eval.comp (continuous_pi fun _ ↦ continuous_const.add continuous_id)
    have ht1 : Filter.Tendsto f₁ (nhdsWithin 0 (Set.Ioi 0)) (nhds (MvPolynomial.eval m gPoly)) := by
      simpa [f₁] using (hf₁.tendsto 0).mono_left nhdsWithin_le_nhds
    have ht2 : Filter.Tendsto f₂ (nhdsWithin 0 (Set.Ioi 0))
        (nhds (MvPolynomial.eval (glOrbitAvg m) gPoly)) := by
      simpa [f₂] using (hf₂.tendsto 0).mono_left nhdsWithin_le_nhds
    let _ : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto_of_tendsto ht1 ht2
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ heps_ineq ε hε)
  let c : ℝ := (∑ q : ℙ F (Fin r → F), m q) / (Fintype.card (ℙ F (Fin r → F)) : ℝ)
  have havg_eq : glOrbitAvg m = c • fun _ : ℙ F (Fin r → F) ↦ (1 : ℝ) := by
    ext p
    rw [glOrbitAvg_const, Pi.smul_apply, smul_eq_mul, mul_one]
  have hc0 : 0 ≤ c := div_nonneg (Finset.sum_nonneg fun q _ ↦ hm q) (Nat.cast_nonneg _)
  have hc1 : c ≤ 1 := div_le_one_of_le₀ hsum (Nat.cast_nonneg _)
  have hhom : gPoly.IsHomogeneous t := projTruncBasisPoly_isHomogeneous htr
  have heval_c : MvPolynomial.eval (glOrbitAvg m) gPoly =
      c ^ t * MvPolynomial.eval (fun _ ↦ (1 : ℝ)) gPoly := by
    rw [havg_eq, hhom.eval_smul]
  have hct_le : c ^ t ≤ 1 := pow_le_one₀ hc0 hc1
  have hone_nonneg : 0 ≤ MvPolynomial.eval (fun _ ↦ (1 : ℝ)) gPoly :=
    (projTruncBasisPoly_eval_one_pos (F := F) htr).le
  exact hlim_le.trans (heval_c ▸ mul_le_of_le_one_left hone_nonneg hct_le)

end MainOptimization

end Papers.arxiv_2610_07370
