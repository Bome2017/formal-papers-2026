module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Semrl, "Order embeddings of real
   matrix domains", arXiv:2606.20126, https://arxiv.org/abs/2606.20126. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20126.Defs
public import PaperLib.LinearAlgebra.Projectivization.Collineation.Lattice
public import TauCeti.Topology.Algebra.Projectivization

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.RealAlgebraic.ProjectorEmbedding
import TauCeti.LinearAlgebra.Projectivization.Projector

/-!
# Projective Space Identification and Topology for Rank-One Projections

Identifies the space `RankOneProj n` (`P_n^1`) of `n × n` real symmetric rank-one orthogonal
projections with real projective space `ℙ ℝ (Fin n → ℝ)`, translating orthogonality and range
collinearity into projective orthogonality and `joinLine` incidence, and transfers compactness and
connectedness of `P_n^1` (`1 ≤ n`). All results are proved under standard Lean axioms.

## Main declarations

* `rankOneProjEquivProjectivization`, `rankOneProjHomeomorphProjectivization`: canonical
  equivalence and homeomorphism `P_n^1 ≃ₜ ℝℙ^{n-1}`.
* `compactSpace_rankOneProj`, `connectedSpace_rankOneProj`, `isCompact_rankOneProj`,
  `isConnected_rankOneProj`: compactness and connectedness of `RankOneProj n` (`1 ≤ n`).
* `areOrthogonalProj_iff_dotProduct_rep_eq_zero`, `range_le_sup_iff_mem_joinLine`: projective
  characterizations of `P ⊥ Q` and `Im P ⊆ Im R + Im Q`.
* `exists_unitVec_eq_rankOneProj`, `trace_rankOneProj`, `trace_mul_rankOneProjOfUnitVec_pair`:
  unit-vector and trace identities on `RankOneProj n`.

## Source correspondence

Citing `orderembedreal.tex` (`arXiv:2606.20126`):
* Section 2, Corollary `\ref{trvtriv}` (line 303), Proposition `\ref{nice}` (lines 598–615),
  Proposition `\ref{nice2}` (lines 701–704), and Proposition `\ref{predmain}` (line 907):
  connectedness and compactness of `P_n^1` and the projective orthogonality/collinearity bridge.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_20126

open Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace Projectivization
open scoped LinearAlgebra.Projectivization

section RankOneProjProjectivization

/-- A nonzero vector `v : Fin n → ℝ` satisfies `v ⬝ᵥ v ≠ 0`. -/
theorem dotProduct_self_ne_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : v ⬝ᵥ v ≠ 0 := by
  intro h0; apply hv; ext i
  have hsum : ∑ k : Fin n, v k ^ 2 = 0 := by simpa [dotProduct, sq] using h0
  have hle := Finset.single_le_sum (fun k _ ↦ sq_nonneg (v k)) (Finset.mem_univ i)
  rw [hsum] at hle; exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (v i)))

/-- Orthogonality against a nonzero vector `w` depends only on the projective class `mk ℝ u hu`. -/
theorem dotProduct_eq_zero_of_mk_eq {n : ℕ} {u v : Fin n → ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hmk : Projectivization.mk ℝ u hu = Projectivization.mk ℝ v hv) {w : Fin n → ℝ}
    (hw : u ⬝ᵥ w = 0) : v ⬝ᵥ w = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp ((mk_eq_mk_iff_mem_span hu hv).mp hmk)
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hu hc.symm
  have h0 : (c • v) ⬝ᵥ w = 0 := hc.symm ▸ hw
  rw [smul_dotProduct, smul_eq_mul, mul_eq_zero] at h0; exact h0.resolve_left hc0

private lemma dotProduct_self_eq_one_of_norm_eq_one {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) : x.ofLp ⬝ᵥ x.ofLp = 1 := by
  have h1 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa [dotProduct] using h1

private lemma ofLp_ne_zero_of_norm_eq_one {n : ℕ}
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) : x.ofLp ≠ 0 := fun h0 ↦ by
  have : x = 0 := PiLp.ext fun i ↦ congr_fun h0 i
  rw [this, norm_zero] at hx; norm_num at hx

private lemma vecMulVec_mulVec_eq {n : ℕ} (u w : Fin n → ℝ) :
    Matrix.vecMulVec u u *ᵥ w = (u ⬝ᵥ w) • u := by
  ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma range_vecMulVec_eq_span {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) :
    LinearMap.range (Matrix.vecMulVec x.ofLp x.ofLp).mulVecLin = Submodule.span ℝ {x.ofLp} := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨w, rfl⟩; rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]; refine ⟨x.ofLp, ?_⟩
    rw [Matrix.mulVecLin_apply, vecMulVec_mulVec_eq, dotProduct_self_eq_one_of_norm_eq_one x hx,
      one_smul]

private lemma exists_nonzero_mem_range_rankOneProj {n : ℕ} (P : RankOneProj n) :
    ∃ v : Fin n → ℝ, v ∈ LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ∧ v ≠ 0 := by
  have _ : Nontrivial (LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) :=
    Module.nontrivial_of_finrank_eq_succ P.2.2
  obtain ⟨w, hw⟩ := exists_ne (0 : LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin)
  exact ⟨w.1, w.2, Subtype.coe_ne_coe.mpr hw⟩

private lemma submodule_mk_eq_range_of_mem {n : ℕ} (P : RankOneProj n) {v : Fin n → ℝ}
    (hv_mem : v ∈ LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) (hv0 : v ≠ 0) :
    (Projectivization.mk ℝ v hv0).submodule =
      LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin := by
  rw [submodule_mk]
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (by simpa using hv_mem)) ?_
  rw [finrank_span_singleton hv0]; exact P.2.2.symm

private lemma rankOneProj_eq_of_unitVec_mem_range {n : ℕ} (P : RankOneProj n)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1)
    (hx_mem : x.ofLp ∈ LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin) :
    rankOneProjOfUnitVec x hx = P := by
  apply Subtype.ext; apply ext_symm; rw [coe_rankOneProjOfUnitVec]
  rcases hx_mem with ⟨w₀, hw₀⟩
  rw [Matrix.mulVecLin_apply] at hw₀
  have hfix : (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp = x.ofLp := by
    calc (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp
      _ = ((P.1 : Matrix (Fin n) (Fin n) ℝ) * (P.1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ w₀ := by
          rw [← Matrix.mulVec_mulVec, hw₀]
      _ = x.ofLp := by rw [P.2.1, hw₀]
  have hsub_eq : LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin =
      Submodule.span ℝ {x.ofLp} := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (by
        simpa using LinearMap.mem_range.mpr ⟨w₀, (Matrix.mulVecLin_apply _ _).trans hw₀⟩))
      ?_).symm
    rw [finrank_span_singleton (ofLp_ne_zero_of_norm_eq_one x hx)]; exact P.2.2.symm
  have hmulVec : ∀ w : Fin n → ℝ,
      Matrix.vecMulVec x.ofLp x.ofLp *ᵥ w = (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w := fun w ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w ∈ Submodule.span ℝ {x.ofLp} from
        hsub_eq ▸ ⟨w, rfl⟩)
    have hdot : x.ofLp ⬝ᵥ w = c := by
      calc x.ofLp ⬝ᵥ w = ((P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.ofLp) ⬝ᵥ w := by rw [hfix]
        _ = x.ofLp ⬝ᵥ ((P.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec]
            conv_lhs => rw [← (symm_isSymm P.1).eq]
            rw [Matrix.vecMul_transpose, dotProduct_comm]
        _ = c := by
            rw [← hc, dotProduct_smul, dotProduct_self_eq_one_of_norm_eq_one x hx,
              smul_eq_mul, mul_one]
    rw [vecMulVec_mulVec_eq, hdot, hc]
  ext i j; simpa [Matrix.mulVec_single] using congr_fun (hmulVec (Pi.single j 1)) i

private noncomputable def unitVecOfProj {n : ℕ} (p : ℙ ℝ (Fin n → ℝ)) :
    EuclideanSpace ℝ (Fin n) := (‖WithLp.toLp 2 p.rep‖)⁻¹ • WithLp.toLp 2 p.rep

private lemma norm_unitVecOfProj {n : ℕ} (p : ℙ ℝ (Fin n → ℝ)) : ‖unitVecOfProj p‖ = 1 :=
  norm_smul_inv_norm fun h0 ↦ p.rep_ne_zero (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)

private lemma ofLp_unitVecOfProj {n : ℕ} (p : ℙ ℝ (Fin n → ℝ)) :
    (unitVecOfProj p).ofLp = (‖WithLp.toLp 2 p.rep‖)⁻¹ • p.rep := rfl

private lemma eq_of_submodule_eq {n : ℕ} {p q : ℙ ℝ (Fin n → ℝ)}
    (h : p.submodule = q.submodule) : p = q := by
  rw [← p.mk_rep, ← q.mk_rep, mk_eq_mk_iff_mem_span p.rep_ne_zero q.rep_ne_zero,
    ← Projectivization.submodule_eq q, ← h, Projectivization.submodule_eq p]
  exact Submodule.mem_span_singleton_self p.rep

/-- Canonical equivalence `P_n^1 ≃ ℝℙ^{n-1}` identifying each rank-one projection `P` with its
one-dimensional range `LinearMap.range P.mulVecLin`. -/
noncomputable def rankOneProjEquivProjectivization (n : ℕ) : RankOneProj n ≃ ℙ ℝ (Fin n → ℝ) where
  toFun P :=
    let h := exists_nonzero_mem_range_rankOneProj P
    Projectivization.mk ℝ (Classical.choose h) (Classical.choose_spec h).2
  invFun p := rankOneProjOfUnitVec (unitVecOfProj p) (norm_unitVecOfProj p)
  left_inv P := by
    refine rankOneProj_eq_of_unitVec_mem_range P _ (norm_unitVecOfProj _) ?_
    let h := exists_nonzero_mem_range_rankOneProj P
    let q := Projectivization.mk ℝ (Classical.choose h) (Classical.choose_spec h).2
    rw [← submodule_mk_eq_range_of_mem P (Classical.choose_spec h).1 (Classical.choose_spec h).2,
      ofLp_unitVecOfProj, Projectivization.submodule_eq q]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self q.rep)
  right_inv p := by
    refine eq_of_submodule_eq ?_
    let Q := rankOneProjOfUnitVec (unitVecOfProj p) (norm_unitVecOfProj p)
    let h := exists_nonzero_mem_range_rankOneProj Q
    rw [submodule_mk_eq_range_of_mem Q (Classical.choose_spec h).1 (Classical.choose_spec h).2,
      coe_rankOneProjOfUnitVec, range_vecMulVec_eq_span _ (norm_unitVecOfProj p),
      ofLp_unitVecOfProj, Projectivization.submodule_eq]
    have hc : (‖WithLp.toLp 2 p.rep‖)⁻¹ ≠ 0 := inv_ne_zero fun h0 ↦ by
      rw [norm_eq_zero] at h0
      exact p.rep_ne_zero (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
    exact Submodule.span_singleton_smul_eq hc.isUnit _

/-- The underlying `ℝ`-submodule of `rankOneProjEquivProjectivization n P` is
`LinearMap.range P.mulVecLin`. -/
theorem submodule_rankOneProjEquivProjectivization (n : ℕ) (P : RankOneProj n) :
    (rankOneProjEquivProjectivization n P).submodule =
      LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin :=
  let h := exists_nonzero_mem_range_rankOneProj P
  submodule_mk_eq_range_of_mem P (Classical.choose_spec h).1 (Classical.choose_spec h).2

/-- Evaluating `rankOneProjEquivProjectivization n` on `rankOneProjOfUnitVec x hx` yields
`Projectivization.mk ℝ x.ofLp hx0`. -/
theorem rankOneProjEquivProjectivization_rankOneProjOfUnitVec (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hx0 : x.ofLp ≠ 0) :
    rankOneProjEquivProjectivization n (rankOneProjOfUnitVec x hx) =
      Projectivization.mk ℝ x.ofLp hx0 := by
  refine eq_of_submodule_eq ?_
  rw [submodule_rankOneProjEquivProjectivization, coe_rankOneProjOfUnitVec,
    range_vecMulVec_eq_span x hx, submodule_mk]

/-- Evaluating `(rankOneProjEquivProjectivization n).symm` on `Projectivization.mk ℝ x.ofLp hx0`
for a unit vector `x` recovers `rankOneProjOfUnitVec x hx`. -/
theorem rankOneProjEquivProjectivization_symm_mk (n : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hx0 : x.ofLp ≠ 0) :
    (rankOneProjEquivProjectivization n).symm (Projectivization.mk ℝ x.ofLp hx0) =
      rankOneProjOfUnitVec x hx := by
  rw [← rankOneProjEquivProjectivization_rankOneProjOfUnitVec n x hx hx0, Equiv.symm_apply_apply]

/-- Every rank-one projection `P : RankOneProj n` is of the form `rankOneProjOfUnitVec x hx`. -/
theorem exists_unitVec_eq_rankOneProj {n : ℕ} (P : RankOneProj n) :
    ∃ (x : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1), P = rankOneProjOfUnitVec x hx :=
  ⟨unitVecOfProj (rankOneProjEquivProjectivization n P),
    norm_unitVecOfProj (rankOneProjEquivProjectivization n P),
    ((rankOneProjEquivProjectivization n).symm_apply_apply P).symm⟩

/-- Every rank-one projection has trace `1`. -/
theorem trace_rankOneProj {n : ℕ} (P : RankOneProj n) :
    (P.1 : Matrix (Fin n) (Fin n) ℝ).trace = 1 := by
  obtain ⟨x, hx, rfl⟩ := exists_unitVec_eq_rankOneProj P
  simpa [coe_rankOneProjOfUnitVec, Matrix.trace, Matrix.vecMulVec_apply, dotProduct] using
    dotProduct_self_eq_one_of_norm_eq_one x hx

/-- For unit vectors `x, y`, `trace ((x xᵀ) * (y yᵀ)) = (x ⬝ᵥ y) ^ 2`. -/
theorem trace_mul_rankOneProjOfUnitVec_pair {n : ℕ}
    (x y : EuclideanSpace ℝ (Fin n)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (((rankOneProjOfUnitVec x hx : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
      (rankOneProjOfUnitVec y hy : SymmetricMatrix n)).trace = (x.ofLp ⬝ᵥ y.ofLp) ^ 2 := by
  have _ := hx; have _ := hy
  simp only [coe_rankOneProjOfUnitVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, dotProduct, sq]
  calc ∑ i : Fin n, ∑ k : Fin n, (x.ofLp i * x.ofLp k) * (y.ofLp k * y.ofLp i)
    _ = ∑ i : Fin n, (x.ofLp i * y.ofLp i) * ∑ k : Fin n, x.ofLp k * y.ofLp k :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (∑ i : Fin n, x.ofLp i * y.ofLp i) * ∑ k : Fin n, x.ofLp k * y.ofLp k :=
        (Finset.sum_mul _ _ _).symm

/-- Two rank-one projections `P, Q` are orthogonal iff the projective representatives of their
ranges are Euclidean-orthogonal. -/
theorem areOrthogonalProj_iff_dotProduct_rep_eq_zero {n : ℕ} (P Q : RankOneProj n) :
    AreOrthogonalProj P Q ↔
      (rankOneProjEquivProjectivization n P).rep ⬝ᵥ
        (rankOneProjEquivProjectivization n Q).rep = 0 := by
  let e := rankOneProjEquivProjectivization n
  let x := unitVecOfProj (e P); let hx := norm_unitVecOfProj (e P)
  let y := unitVecOfProj (e Q); let hy := norm_unitVecOfProj (e Q)
  have hP : P = rankOneProjOfUnitVec x hx := (e.symm_apply_apply P).symm
  have hQ : Q = rankOneProjOfUnitVec y hy := (e.symm_apply_apply Q).symm
  have hxy : x.ofLp ⬝ᵥ y.ofLp =
      ((‖WithLp.toLp 2 (e P).rep‖)⁻¹ * (‖WithLp.toLp 2 (e Q).rep‖)⁻¹) *
        ((e P).rep ⬝ᵥ (e Q).rep) := by
    simp only [x, y, ofLp_unitVecOfProj, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
  have hc_ne : (‖WithLp.toLp 2 (e P).rep‖)⁻¹ * (‖WithLp.toLp 2 (e Q).rep‖)⁻¹ ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero fun h0 ↦ ?_) (inv_ne_zero fun h0 ↦ ?_) <;>
    · rw [norm_eq_zero] at h0
      exact Projectivization.rep_ne_zero _ (funext fun i ↦ congr_fun (congrArg WithLp.ofLp h0) i)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htr : (((rankOneProjOfUnitVec x hx : SymmetricMatrix n) : Matrix (Fin n) (Fin n) ℝ) *
        (rankOneProjOfUnitVec y hy : SymmetricMatrix n)).trace = 0 := by
      rw [← hP, ← hQ, areOrthogonalProj_iff.mp h, Matrix.trace_zero]
    rw [trace_mul_rankOneProjOfUnitVec_pair, sq_eq_zero_iff, hxy, mul_eq_zero] at htr
    exact htr.resolve_left hc_ne
  · rw [areOrthogonalProj_iff, hP, hQ, coe_rankOneProjOfUnitVec, coe_rankOneProjOfUnitVec]
    have hdot0 : x.ofLp ⬝ᵥ y.ofLp = 0 := by rw [hxy, h, mul_zero]
    ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply]
    calc ∑ k : Fin n, (x.ofLp i * x.ofLp k) * (y.ofLp k * y.ofLp j)
      _ = x.ofLp i * (x.ofLp ⬝ᵥ y.ofLp) * y.ofLp j := by
          simp only [dotProduct, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = 0 := by rw [hdot0, mul_zero, zero_mul]

/-- Range inclusion `Im P ≤ Im R ⊔ Im Q` is equivalent to projective collinearity
`e P ∈ joinLine (e R) (e Q)`. -/
theorem range_le_sup_iff_mem_joinLine {n : ℕ} (P Q R : RankOneProj n) :
    LinearMap.range (P.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ≤
      LinearMap.range (R.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ⊔
        LinearMap.range (Q.1 : Matrix (Fin n) (Fin n) ℝ).mulVecLin ↔
      rankOneProjEquivProjectivization n P ∈
        joinLine (rankOneProjEquivProjectivization n R)
          (rankOneProjEquivProjectivization n Q) := by
  let e := rankOneProjEquivProjectivization n
  rw [← submodule_rankOneProjEquivProjectivization n P,
    ← submodule_rankOneProjEquivProjectivization n R,
    ← submodule_rankOneProjEquivProjectivization n Q, ← submodule_joinLine,
    Projectivization.submodule_eq (e P), Submodule.span_singleton_le_iff_mem,
    Subspace.mem_submodule_iff _ (e P).rep_ne_zero, (e P).mk_rep]

end RankOneProjProjectivization

section RankOneProjTopology

private lemma coe_symm_rankOneProjEquiv_eq_projector {n : ℕ} (p : ℙ ℝ (Fin n → ℝ)) :
    (((rankOneProjEquivProjectivization n).symm p : SymmetricMatrix n) :
        Matrix (Fin n) (Fin n) ℝ) =
      Projectivization.projector p := by
  change ((rankOneProjOfUnitVec (unitVecOfProj p) (norm_unitVecOfProj p) : SymmetricMatrix n) :
      Matrix (Fin n) (Fin n) ℝ) = Projectivization.projector p
  rw [coe_rankOneProjOfUnitVec, ofLp_unitVecOfProj]
  conv_rhs => rw [← p.mk_rep, Projectivization.projector_mk, TauCeti.rankOneProjector_def]
  have hnorm_sq : ‖WithLp.toLp 2 p.rep‖ ^ 2 = p.rep ⬝ᵥ p.rep := by
    have h1 : ⟪WithLp.toLp 2 p.rep, WithLp.toLp 2 p.rep⟫_ℝ = ‖WithLp.toLp 2 p.rep‖ ^ 2 :=
      real_inner_self_eq_norm_sq _
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h1; simpa using h1.symm
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  rw [← hnorm_sq]; ring

/-- Canonical homeomorphism `P_n^1 ≃ₜ ℝℙ^{n-1}`. -/
@[expose] noncomputable def rankOneProjHomeomorphProjectivization (n : ℕ) :
    RankOneProj n ≃ₜ ℙ ℝ (Fin n → ℝ) where
  toEquiv := rankOneProjEquivProjectivization n
  continuous_toFun := by
    change Continuous (fun P : RankOneProj n ↦ rankOneProjEquivProjectivization n P)
    have hcomp : Projectivization.projector ∘ rankOneProjEquivProjectivization n =
        fun P : RankOneProj n ↦ (P.1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext P i j
      rw [Function.comp_apply, ← coe_symm_rankOneProjEquiv_eq_projector]
      simp [Equiv.symm_apply_apply]
    rw [(Projectivization.isClosedEmbedding_projector (ι := Fin n)).isInducing.continuous_iff,
      hcomp]
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    change Continuous (fun p : ℙ ℝ (Fin n → ℝ) ↦ (rankOneProjEquivProjectivization n).symm p)
    have h1 : Topology.IsInducing (Subtype.val : SymmetricMatrix n → Matrix (Fin n) (Fin n) ℝ) :=
      ⟨rfl⟩
    have h2 : Topology.IsInducing (Subtype.val : RankOneProj n → SymmetricMatrix n) :=
      ⟨rfl⟩
    have hind : Topology.IsInducing
        (fun P : RankOneProj n ↦ (P.1 : Matrix (Fin n) (Fin n) ℝ)) :=
      h1.comp h2
    rw [hind.continuous_iff]
    have hcomp : (fun P : RankOneProj n ↦ (P.1 : Matrix (Fin n) (Fin n) ℝ)) ∘
        (rankOneProjEquivProjectivization n).symm = Projectivization.projector :=
      funext coe_symm_rankOneProjEquiv_eq_projector
    rw [hcomp]
    exact Projectivization.continuous_projector

@[simp]
theorem rankOneProjHomeomorphProjectivization_apply {n : ℕ} (P : RankOneProj n) :
    rankOneProjHomeomorphProjectivization n P = rankOneProjEquivProjectivization n P :=
  rfl

theorem coe_rankOneProjHomeomorphProjectivization {n : ℕ} :
    ⇑(rankOneProjHomeomorphProjectivization n) = rankOneProjEquivProjectivization n :=
  rfl

/-- `RankOneProj n` (`P_n^1`) is a compact topological space. -/
theorem compactSpace_rankOneProj (n : ℕ) : CompactSpace (RankOneProj n) :=
  (rankOneProjHomeomorphProjectivization n).symm.compactSpace

/-- `RankOneProj n` (`P_n^1`) is compact as a subset `Set.univ`. -/
theorem isCompact_rankOneProj (n : ℕ) : IsCompact (Set.univ : Set (RankOneProj n)) :=
  @isCompact_univ _ _ (compactSpace_rankOneProj n)

/-- For `1 ≤ n`, `RankOneProj n` (`P_n^1`) is path-connected. -/
theorem pathConnectedSpace_rankOneProj {n : ℕ} (hn : 1 ≤ n) :
    PathConnectedSpace (RankOneProj n) := by
  have : Nontrivial (Fin n → ℝ) :=
    ⟨⟨Pi.single ⟨0, hn⟩ 1, 0, fun h ↦ by have := congr_fun h ⟨0, hn⟩; simp at this⟩⟩
  exact (rankOneProjHomeomorphProjectivization n).symm.pathConnectedSpace

/-- For `1 ≤ n`, `RankOneProj n` (`P_n^1`) is connected. -/
theorem connectedSpace_rankOneProj {n : ℕ} (hn : 1 ≤ n) : ConnectedSpace (RankOneProj n) :=
  @PathConnectedSpace.connectedSpace _ _ (pathConnectedSpace_rankOneProj hn)

/-- For `1 ≤ n`, `(Set.univ : Set (RankOneProj n))` is connected. -/
theorem isConnected_rankOneProj {n : ℕ} (hn : 1 ≤ n) :
    IsConnected (Set.univ : Set (RankOneProj n)) :=
  @isConnected_univ _ _ (connectedSpace_rankOneProj hn)

end RankOneProjTopology

end Papers.arxiv_2606_20126
