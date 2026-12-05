module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Grundbacher, Tomasz Kobos,
   "John-type decompositions for affinely-optimal positions of convex bodies", arXiv:2602.14847
   (v1), https://arxiv.org/abs/2602.14847. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.Convex.SmoothBody
public import PaperLib.Geometry.IsotropicConvex.LogConcavePillars
public import Papers.arxiv_2602_14847.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Data.Sym.Card
import Papers.arxiv_2602_14847.BanachMazur
import Papers.arxiv_2602_14847.GeneralDecomp
import Papers.arxiv_2602_14847.MeanEllipsoid
import Papers.arxiv_2602_14847.SubspaceSeparation

/-!
# Euclidean Ball Characterizations of Affinely-Optimal Positions

Formalization of the characterizations of affinely-optimal containment chains and Banach–Mazur
distance positions involving the Euclidean unit ball from *John-type decompositions for
affinely-optimal positions of convex bodies* (`arXiv:2602.14847v1`), proved under standard Lean
axioms.

## Main declarations

- **General inner/outer bodies around the Euclidean ball**: `thm_euclidean2`,
  `thm_euclidean2_one_iff_two`, `thm_euclidean2_two_iff_three`, `thm_euclidean2_one_iff_three`,
  `thm_euclidean2_sum_weights`, `thm_euclidean2_exists_card_le`.
- **Banach–Mazur distance position of a general convex body to the Euclidean ball**:
  `thm_euclidean`, `thm_euclidean_one_iff_two`, `thm_euclidean_two_iff_three`,
  `thm_euclidean_one_iff_three`, `thm_euclidean_sum_weights`, `thm_euclidean_exists_card_le`.
- **Origin-symmetric Ader characterization and boundary-radius counterexample**:
  `thm_ader_cond`, `thm_ader_cond_one_iff_two`, `thm_ader_cond_two_iff_three`,
  `thm_ader_cond_one_iff_three`, `thm_ader_cond_sum_weights`, `thm_ader_cond_exists_card_le`,
  `ader_cond_literal_counterexample`.

## Source correspondence

Compiled source (`arXiv:2602.14847v1`):
`John-TypeDecompositionsForAffinely-OptimalPositionsOfConvexBodies.tex`.
- `thm:euclidean2` (L395–426; proof L1703–1844): `thm_euclidean2`, `thm_euclidean2_sum_weights`,
  `thm_euclidean2_exists_card_le`.
- `thm:euclidean` (L359–390; proof L1848–1904): `thm_euclidean`, `thm_euclidean_sum_weights`,
  `thm_euclidean_exists_card_le`.
- `thm:ader_cond` (L191–214): `thm_ader_cond`, `thm_ader_cond_sum_weights`,
  `thm_ader_cond_exists_card_le`, `ader_cond_literal_counterexample`.

## Formalization notes

In `thm:ader_cond` (L197–198 and L204–205), the radii `r` and `R` in the boundary contact-set
descriptions are transposed (`y ∈ bd(K) ∩ bd(R B^n)` and `z ∈ bd(K) ∩ bd(r B^n)` instead of
`y ∈ bd(K) ∩ bd(r B^n)` and `z ∈ bd(K) ∩ bd(R B^n)`, whereas L201, L213, and `thm:euclidean`
L369–377 use inner radius `r` for `y` and outer radius `R` for `z`). Under the literal transposed
wording, both condition (ii) and the weight-sum identity `r^2 ∑ λ_i = R^2 ∑ μ_j` fail on the
planar unit square `[-1, 1]^2` (`r = 1`, `R = √2`); see `ader_cond_literal_counterexample` and
`Papers/arxiv-2602.14847/README.md` (`## Formalization Notes`).
-/

public section

open Filter InnerProductSpace Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2602_14847

/-! ### Symmetric Rank-One Coordinates and Helly Cardinality Sharpening -/

section SymFrobHelpers

private abbrev SymMatSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ :=
  EuclideanSpace ℝ (Sym2 (Fin (Module.finrank ℝ E)))

private abbrev SymFrobSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Type _ :=
  WithLp 2 (SymMatSpace E × E)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def symRankOne (u : E) : SymMatSpace E :=
  let B := stdOrthonormalBasis ℝ E
  WithLp.toLp 2 (Sym2.lift ⟨fun k l ↦ ⟪B k, u⟫_ℝ * ⟪B l, u⟫_ℝ, fun _ _ ↦ mul_comm _ _⟩)

private noncomputable def symFrobVec (u : E) : SymFrobSpace E :=
  WithLp.toLp 2 (symRankOne u, u)

private def evalSym2 (k l : Fin (Module.finrank ℝ E)) : SymMatSpace E →ₗ[ℝ] ℝ where
  toFun w := w.ofLp s(k, l)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (E) in
private noncomputable def idSymVec : SymMatSpace E :=
  WithLp.toLp 2 (Sym2.lift ⟨fun k l ↦ if k = l then (1 : ℝ) else 0, fun k l ↦ by simp [eq_comm]⟩)

omit [FiniteDimensional ℝ E] in
private lemma sum_sym2_idSymVec_mul (f : Sym2 (Fin (Module.finrank ℝ E)) → ℝ) :
    ∑ q : Sym2 (Fin (Module.finrank ℝ E)), f q * (idSymVec E).ofLp q =
      ∑ k : Fin (Module.finrank ℝ E), f s(k, k) := by
  let n := Module.finrank ℝ E
  have hinj : Function.Injective (fun k : Fin n ↦ s(k, k)) := fun _ _ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1
  let emb : Fin n ↪ Sym2 (Fin n) := ⟨fun k ↦ s(k, k), hinj⟩
  rw [show (∑ k : Fin n, f s(k, k)) = ∑ k : Fin n, f (emb k) from rfl,
    ← Finset.sum_map Finset.univ emb f]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun q hq ↦ ?_)
  · refine Sym2.ind (fun k l hnot' ↦ ?_) q hnot
    have hne : k ≠ l := fun hkl ↦ hnot' (Finset.mem_map.mpr ⟨k, Finset.mem_univ k, hkl ▸ rfl⟩)
    simp [idSymVec, hne]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hq; simp [emb, idSymVec]

private lemma inner_idSymVec_symRankOne (u : E) : ⟪idSymVec E, symRankOne u⟫_ℝ = ‖u‖ ^ 2 := by
  let B := stdOrthonormalBasis ℝ E
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]; rw [sum_sym2_idSymVec_mul]
  have hnorm : ∑ k : Fin (Module.finrank ℝ E), ⟪B k, u⟫_ℝ * ⟪B k, u⟫_ℝ = ‖u‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs, sq] using B.sum_sq_norm_inner_right u
  exact (Finset.sum_congr rfl fun k _ ↦ by simp [symRankOne, B]).trans hnorm

omit [FiniteDimensional ℝ E] in
private lemma inner_idSymVec_self : ⟪idSymVec E, idSymVec E⟫_ℝ = (Module.finrank ℝ E : ℝ) := by
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  rw [sum_sym2_idSymVec_mul]; simp [idSymVec]

omit [FiniteDimensional ℝ E] in
private lemma finrank_symMatSpace :
    Module.finrank ℝ (SymMatSpace E) =
      Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 := by
  simp [finrank_euclideanSpace, Sym2.card, Nat.choose_two_right, Nat.mul_comm]

private lemma rankOne_eq_of_sum_symRankOne_eq {N M : ℕ} {y : Fin N → E} {z : Fin M → E}
    {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hEq : ∑ i, lam i • symRankOne (y i) = ∑ j, mu j • symRankOne (z j)) :
    ∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j := by
  let B := stdOrthonormalBasis ℝ E
  have heval (k l : Fin (Module.finrank ℝ E)) (u : E) :
      evalSym2 k l (symRankOne u) = ⟪B k, u⟫_ℝ * ⟪B l, u⟫_ℝ := rfl
  have hentry (k l : Fin (Module.finrank ℝ E)) :
      ∑ i, lam i * (⟪B k, y i⟫_ℝ * ⟪B l, y i⟫_ℝ) =
        ∑ j, mu j * (⟪B k, z j⟫_ℝ * ⟪B l, z j⟫_ℝ) := by
    simpa only [map_sum, map_smul, smul_eq_mul, heval] using congrArg (evalSym2 k l) hEq
  intro x; apply B.repr.injective; ext l; simp only [OrthonormalBasis.repr_apply_apply]
  have hexp (L : ℕ) (u : Fin L → E) (wt : Fin L → ℝ) :
      ⟪B l, ∑ i, (wt i * ⟪x, u i⟫_ℝ) • u i⟫_ℝ =
        ∑ k : Fin (Module.finrank ℝ E), ⟪B k, x⟫_ℝ *
          ∑ i, wt i * (⟪B k, u i⟫_ℝ * ⟪B l, u i⟫_ℝ) := by
    have hx_in (i : Fin L) :
        ⟪x, u i⟫_ℝ = ∑ k : Fin (Module.finrank ℝ E), ⟪B k, x⟫_ℝ * ⟪B k, u i⟫_ℝ := by
      simpa [real_inner_comm (B _) x] using (B.sum_inner_mul_inner x (u i)).symm
    rw [inner_sum]; simp_rw [real_inner_smul_right, hx_in, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp N y lam, hexp M z mu]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hentry k l]

private lemma symRankOne_weighted_eq {N₀ M₀ : ℕ} {y₀ : Fin N₀ → E} {z₀ : Fin M₀ → E}
    {lam₀ : Fin N₀ → ℝ} {mu₀ : Fin M₀ → ℝ} (S : ℝ)
    (hEq₀ : ∀ x : E, ∑ i, (lam₀ i * ⟪x, y₀ i⟫_ℝ) • y₀ i =
      ∑ j, (mu₀ j * ⟪x, z₀ j⟫_ℝ) • z₀ j) :
    ∑ i, (lam₀ i / S) • symRankOne (y₀ i) = ∑ j, (mu₀ j / S) • symRankOne (z₀ j) := by
  let B := stdOrthonormalBasis ℝ E
  have heval (k l : Fin (Module.finrank ℝ E)) (u : E) :
      evalSym2 k l (symRankOne u) = ⟪B k, u⟫_ℝ * ⟪B l, u⟫_ℝ := rfl
  ext q; refine Sym2.ind (fun k l ↦ ?_) q
  have hkl : ⟪B l, ∑ i, (lam₀ i * ⟪B k, y₀ i⟫_ℝ) • y₀ i⟫_ℝ =
      ⟪B l, ∑ j, (mu₀ j * ⟪B k, z₀ j⟫_ℝ) • z₀ j⟫_ℝ := by rw [hEq₀ (B k)]
  simp only [inner_sum, real_inner_smul_right] at hkl
  change evalSym2 k l _ = evalSym2 k l _
  simp only [map_sum, map_smul, smul_eq_mul, heval, div_eq_mul_inv]
  calc ∑ i, lam₀ i * S⁻¹ * (⟪B k, y₀ i⟫_ℝ * ⟪B l, y₀ i⟫_ℝ)
      = S⁻¹ * ∑ i, lam₀ i * ⟪B k, y₀ i⟫_ℝ * ⟪B l, y₀ i⟫_ℝ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = S⁻¹ * ∑ j, mu₀ j * ⟪B k, z₀ j⟫_ℝ * ⟪B l, z₀ j⟫_ℝ := by rw [hkl]
    _ = ∑ j, mu₀ j * S⁻¹ * (⟪B k, z₀ j⟫_ℝ * ⟪B l, z₀ j⟫_ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma extract_pos_convex_comb {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Finset V} {w₀ : V} (hw₀ : w₀ ∈ convexHull ℝ (S : Set V)) :
    ∃ (N : ℕ) (pts : Fin N → V) (wt : Fin N → ℝ),
      0 < N ∧ N ≤ S.card ∧ (∀ i, pts i ∈ S) ∧ (∀ i, 0 < wt i) ∧ ∑ i, wt i • pts i = w₀ := by
  classical
  rw [Finset.convexHull_eq] at hw₀; obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ := hw₀
  let S' : Finset V := S.filter (fun q ↦ 0 < w q)
  have hw_zero : ∀ q ∈ S, q ∉ S' → w q = 0 := fun q hq hnot ↦
    le_antisymm (not_lt.mp fun hpos ↦ hnot (Finset.mem_filter.mpr ⟨hq, hpos⟩)) (hw_nn q hq)
  have hw'_sum : ∑ q ∈ S', w q = 1 :=
    (Finset.sum_subset (Finset.filter_subset _ _) hw_zero).trans hw_sum
  have hw'_comb : ∑ q ∈ S', w q • q = w₀ := by
    rw [← hw_comb, Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ by simp [hw_zero q hq hnot]
  have hN_pos : 0 < S'.card := Finset.card_pos.mpr <| by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne; simp [hne] at hw'_sum
  let e : Fin S'.card ≃ S' := S'.equivFin.symm
  exact ⟨S'.card, fun i ↦ (e i : V), fun i ↦ w (e i), hN_pos, Finset.card_filter_le _ _,
    fun i ↦ Finset.filter_subset _ _ (e i).2, fun i ↦ (Finset.mem_filter.mp (e i).2).2,
    (Equiv.sum_comp e (fun q ↦ w q • (q : V))).trans
      ((Finset.sum_coe_sort S' (fun q ↦ w q • q)).trans hw'_comb)⟩

private lemma helly_pos_comb_on_mk {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (p₀ : W) {VA VH : Submodule ℝ W} (hVA : VA ≤ VH)
    {N₀ M₀ : ℕ} (hN₀ : 0 < N₀) (hM₀ : 0 < M₀) (f : Fin N₀ → W) (g : Fin M₀ → W)
    {lam₀ : Fin N₀ → ℝ} {mu₀ : Fin M₀ → ℝ} (hlam₀ : ∀ i, 0 < lam₀ i) (hmu₀ : ∀ j, 0 < mu₀ j)
    (hsum_eq : ∑ i, lam₀ i = ∑ j, mu₀ j)
    (hfH : ∀ i, f i - p₀ ∈ VH) (hgH : ∀ j, g j - p₀ ∈ VH)
    (hcomb_eq : ∑ i, (lam₀ i / ∑ k, lam₀ k) • f i = ∑ j, (mu₀ j / ∑ k, lam₀ k) • g j)
    (hmem_VA : (∑ i, (lam₀ i / ∑ k, lam₀ k) • f i) - p₀ ∈ VA) :
    ∃ (N M : ℕ) (idxY : Fin N → Fin N₀) (idxZ : Fin M → Fin M₀) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ 2 * (Module.finrank ℝ VH + 1) - Module.finrank ℝ VA ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      ∑ i, lam i • f (idxY i) = ∑ j, mu j • g (idxZ j) ∧
      (∑ i, lam i • f (idxY i)) - p₀ ∈ VA := by
  let A : AffineSubspace ℝ W := AffineSubspace.mk' p₀ VA
  let H : AffineSubspace ℝ W := AffineSubspace.mk' p₀ VH
  have hAH : A ≤ H := fun _ hw ↦ AffineSubspace.mem_mk'.mpr (hVA (AffineSubspace.mem_mk'.mp hw))
  let S : ℝ := ∑ k, lam₀ k
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hlam₀ i) ⟨⟨0, hN₀⟩, Finset.mem_univ _⟩
  have hpos_hull {L : ℕ} (hL : 0 < L) (pts : Fin L → W) (wt : Fin L → ℝ)
      (hwt : ∀ i, 0 < wt i) (hs1 : ∑ i, wt i = 1) :
      (∑ i, wt i • pts i) ∈ convexHull ℝ (Set.range pts) := by
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    rw [← Finset.centerMass_eq_of_sum_1 Finset.univ pts hs1]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ (hwt i).le)
      (hs1 ▸ one_pos) (fun i _ ↦ Set.mem_range_self i)
  have hlam₁ : ∑ i, (lam₀ i / S) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hS_pos.ne'
  have hmu₁ : ∑ j, (mu₀ j / S) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, ← hsum_eq]; exact mul_inv_cancel₀ hS_pos.ne'
  have hnot_disj : ¬ Disjoint (convexHull ℝ (Set.range f) ∩ convexHull ℝ (Set.range g))
      (A : Set W) := by
    refine Set.not_disjoint_iff.mpr ⟨∑ i, (lam₀ i / S) • f i, ⟨?_, ?_⟩,
      AffineSubspace.mem_mk'.mpr (by simpa [vsub_eq_sub] using hmem_VA)⟩
    · exact hpos_hull hN₀ f _ (fun i ↦ div_pos (hlam₀ i) hS_pos) hlam₁
    · rw [hcomb_eq]; exact hpos_hull hM₀ g _ (fun j ↦ div_pos (hmu₀ j) hS_pos) hmu₁
  have hhelly := mt (lem_separation_affine_helly_relative (Set.finite_range f).isCompact
    (Set.finite_range g).isCompact hAH ⟨p₀, AffineSubspace.self_mem_mk' p₀ VA⟩
    (by rintro _ ⟨i, rfl⟩; exact AffineSubspace.mem_mk'.mpr (by simpa [vsub_eq_sub] using hfH i))
    (by rintro _ ⟨j, rfl⟩; exact AffineSubspace.mem_mk'.mpr (by simpa [vsub_eq_sub] using hgH j))
    ).mpr hnot_disj
  push Not at hhelly
  obtain ⟨Y', Z', hY'_sub, hZ'_sub, hcard, hnd⟩ := hhelly
  rw [AffineSubspace.direction_mk' p₀ VH, AffineSubspace.direction_mk' p₀ VA] at hcard
  obtain ⟨w₁, ⟨hw₁Y, hw₁Z⟩, hw₁A⟩ := Set.not_disjoint_iff.mp hnd
  obtain ⟨N, qY, lam, hN_pos, hN_le, hqY_mem, hlam_pos, hqY_sum⟩ := extract_pos_convex_comb hw₁Y
  obtain ⟨M, qZ, mu, hM_pos, hM_le, hqZ_mem, hmu_pos, hqZ_sum⟩ := extract_pos_convex_comb hw₁Z
  let idxY : Fin N → Fin N₀ := fun i ↦ (hY'_sub (hqY_mem i)).choose
  let idxZ : Fin M → Fin M₀ := fun j ↦ (hZ'_sub (hqZ_mem j)).choose
  have hsY : ∑ i, lam i • f (idxY i) = w₁ :=
    (Finset.sum_congr rfl fun i _ ↦ congrArg (lam i • ·) (hY'_sub (hqY_mem i)).choose_spec).trans
      hqY_sum
  have hsZ : ∑ j, mu j • g (idxZ j) = w₁ :=
    (Finset.sum_congr rfl fun j _ ↦ congrArg (mu j • ·) (hZ'_sub (hqZ_mem j)).choose_spec).trans
      hqZ_sum
  have hw₁_VA : w₁ - p₀ ∈ VA := by simpa [vsub_eq_sub] using AffineSubspace.mem_mk'.mp hw₁A
  exact ⟨N, M, idxY, idxZ, lam, mu, hN_pos, hM_pos, (add_le_add hN_le hM_le).trans hcard,
    hlam_pos, hmu_pos, hsY.trans hsZ.symm, hsY.symm ▸ hw₁_VA⟩

private lemma comb_mem_orthogonal_span {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {L : ℕ} (hL : 0 < L) {idV p₀ : W} (hp₀ : ⟪idV, p₀⟫_ℝ = 1) (pts : Fin L → W)
    (hpts : ∀ i, pts i - p₀ ∈ (Submodule.span ℝ {idV})ᗮ) {wt : Fin L → ℝ}
    (hwt : ∀ i, 0 < wt i) :
    (∑ i, (wt i / ∑ k, wt k) • pts i) - p₀ ∈ (Submodule.span ℝ {idV})ᗮ := by
  let S : ℝ := ∑ k, wt k
  have hS_pos : 0 < S := Finset.sum_pos (fun i _ ↦ hwt i) ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hs1 : ∑ i, (wt i / S) = 1 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]; exact mul_inv_cancel₀ hS_pos.ne'
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_sum, hp₀]
  have h1 (i : Fin L) : ⟪idV, (wt i / S) • pts i⟫_ℝ = wt i / S := by
    have hi := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hpts i)
    rw [inner_sub_right, hp₀, sub_eq_zero] at hi
    rw [real_inner_smul_right, hi, mul_one]
  dsimp only [S] at h1 hs1 ⊢
  simp only [h1, hs1, sub_self]

private lemma reduce_sym_decomp_with_barycenter [Nontrivial E] {PY PZ : E → Prop}
    {N₀ M₀ : ℕ} {y₀ : Fin N₀ → E} {z₀ : Fin M₀ → E} {lam₀ : Fin N₀ → ℝ} {mu₀ : Fin M₀ → ℝ}
    (hN₀ : 0 < N₀) (hM₀ : 0 < M₀) (hy₀ : ∀ i, PY (y₀ i)) (hz₀ : ∀ j, PZ (z₀ j))
    (hy_norm : ∀ i, ‖y₀ i‖ = 1) (hz_norm : ∀ j, ‖z₀ j‖ = 1)
    (hlam₀ : ∀ i, 0 < lam₀ i) (hmu₀ : ∀ j, 0 < mu₀ j)
    (hEq₀ : ∀ x : E, ∑ i, (lam₀ i * ⟪x, y₀ i⟫_ℝ) • y₀ i = ∑ j, (mu₀ j * ⟪x, z₀ j⟫_ℝ) • z₀ j)
    (hby₀ : ∑ i, lam₀ i • y₀ i = 0) (hbz₀ : ∑ j, mu₀ j • z₀ j = 0)
    (hsum_eq : ∑ i, lam₀ i = ∑ j, mu₀ j) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 5) / 2 + 1 ∧
      (∀ i, PY (y i)) ∧ (∀ j, PZ (z j)) ∧ (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
      ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 := by
  let n := Module.finrank ℝ E; let d := n * (n + 1) / 2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let fstLin : SymFrobSpace E →ₗ[ℝ] SymMatSpace E :=
    { toFun := fun w ↦ (WithLp.ofLp w).fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let sndLin : SymFrobSpace E →ₗ[ℝ] E :=
    { toFun := fun w ↦ (WithLp.ofLp w).snd, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfst (u : E) : fstLin (symFrobVec u) = symRankOne u := rfl
  have hsnd (u : E) : sndLin (symFrobVec u) = u := rfl
  let U : Submodule ℝ (SymFrobSpace E) := LinearMap.ker sndLin
  let idV : SymFrobSpace E := WithLp.toLp 2 (idSymVec E, 0)
  have hidV_norm : ⟪idV, idV⟫_ℝ = (n : ℝ) := by
    change ⟪WithLp.toLp 2 (idSymVec E, (0 : E)), WithLp.toLp 2 (idSymVec E, (0 : E))⟫_ℝ = _
    rw [WithLp.prod_inner_apply, inner_zero_left, add_zero, inner_idSymVec_self]
  have hidV_ne : idV ≠ 0 := fun h0 ↦ hn_ne (by rw [h0, inner_zero_left] at hidV_norm; linarith)
  let p₀ : SymFrobSpace E := (n : ℝ)⁻¹ • idV
  have hp₀_U : p₀ ∈ U := U.smul_mem _ (show idV ∈ U from rfl)
  have hp₀_id : ⟪idV, p₀⟫_ℝ = 1 := by rw [real_inner_smul_right, hidV_norm, inv_mul_cancel₀ hn_ne]
  let VH : Submodule ℝ (SymFrobSpace E) := (Submodule.span ℝ {idV})ᗮ
  have hmem_VH (u : E) (hu : ‖u‖ = 1) : symFrobVec u - p₀ ∈ VH := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hp₀_id, sub_eq_zero]
    change ⟪WithLp.toLp 2 (idSymVec E, (0 : E)), WithLp.toLp 2 (symRankOne u, u)⟫_ℝ = 1
    rw [WithLp.prod_inner_apply, inner_zero_left, add_zero, inner_idSymVec_symRankOne, hu, one_pow]
  let S : ℝ := ∑ k, lam₀ k
  have hdiv0 {L : ℕ} (u : Fin L → E) (wt : Fin L → ℝ) (h0 : ∑ i, wt i • u i = 0) :
      ∑ i, (wt i / S) • u i = 0 := by
    have h1 : ∑ i, (wt i / S) • u i = S⁻¹ • ∑ i, wt i • u i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv, mul_comm, smul_smul]
    rw [h1, h0, smul_zero]
  have hcomb : ∑ i, (lam₀ i / S) • symFrobVec (y₀ i) = ∑ j, (mu₀ j / S) • symFrobVec (z₀ j) := by
    apply WithLp.ofLp_injective; refine Prod.ext ?_ ?_
    · change fstLin _ = fstLin _; simp only [map_sum, map_smul, hfst]
      exact symRankOne_weighted_eq S hEq₀
    · change sndLin _ = sndLin _; simp only [map_sum, map_smul, hsnd]
      rw [hdiv0 y₀ lam₀ hby₀, hdiv0 z₀ mu₀ hbz₀]
  have hwU : (∑ i, (lam₀ i / S) • symFrobVec (y₀ i)) ∈ U := by
    change sndLin _ = 0; simp only [map_sum, map_smul, hsnd]; exact hdiv0 y₀ lam₀ hby₀
  obtain ⟨N, M, idxY, idxZ, lam, mu, hN, hM, hcard, hlam, hmu, hEqF, hVAF⟩ :=
    helly_pos_comb_on_mk p₀ (VA := VH ⊓ U) inf_le_left hN₀ hM₀ (fun i ↦ symFrobVec (y₀ i))
      (fun j ↦ symFrobVec (z₀ j)) hlam₀ hmu₀ hsum_eq
      (fun i ↦ hmem_VH _ (hy_norm i)) (fun j ↦ hmem_VH _ (hz_norm j)) hcomb
      ⟨comb_mem_orthogonal_span hN₀ hp₀_id _ (fun i ↦ hmem_VH _ (hy_norm i)) hlam₀,
        U.sub_mem hwU hp₀_U⟩
  have hfin_Frob : Module.finrank ℝ (SymFrobSpace E) = d + n := by
    rw [(WithLp.linearEquiv 2 ℝ (SymMatSpace E × E)).finrank_eq, Module.finrank_prod,
      finrank_symMatSpace (E := E)]
  have hfin_U : Module.finrank ℝ U = d := by
    let eU : SymMatSpace E ≃ₗ[ℝ] U :=
      { toFun := fun m ↦ ⟨WithLp.toLp 2 (m, 0), rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl (add_zero 0).symm))
        map_smul' := fun c _ ↦
          Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl (smul_zero c).symm))
        invFun := fun u ↦ (WithLp.ofLp u.1).fst, left_inv := fun _ ↦ rfl
        right_inv := fun u ↦ Subtype.ext (WithLp.ofLp_injective _ (Prod.ext rfl u.2.symm)) }
    rw [← eU.finrank_eq, finrank_symMatSpace (E := E)]
  have hsum_VH : 1 + Module.finrank ℝ VH = d + n := by
    have h := (Submodule.span ℝ {idV}).finrank_add_finrank_orthogonal
    rwa [finrank_span_singleton hidV_ne, hfin_Frob] at h
  have hsum_VAU : (d + n) + Module.finrank ℝ (VH ⊓ U : Submodule ℝ (SymFrobSpace E)) =
      Module.finrank ℝ VH + d := by
    have hsup_top : VH ⊔ U = ⊤ := eq_top_iff.mpr fun w _ ↦ by
      let α : ℝ := ⟪idV, w⟫_ℝ / (n : ℝ)
      have hw_VH : w - α • idV ∈ VH := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
          real_inner_smul_right, hidV_norm, div_mul_cancel₀ _ hn_ne, sub_self]
      exact (sub_add_cancel w (α • idV)) ▸ Submodule.add_mem_sup hw_VH (U.smul_mem α (by rfl))
    have h := Submodule.finrank_sup_add_finrank_inf_eq VH U
    rwa [hsup_top, finrank_top, hfin_Frob, hfin_U] at h
  have hd_add : d + 2 * n = n * (n + 5) / 2 := by
    rw [show n * (n + 5) = n * (n + 1) + 2 * (2 * n) by ring, Nat.add_mul_div_left _ _ two_pos]
  have hdim : 2 * (Module.finrank ℝ VH + 1) -
      Module.finrank ℝ (VH ⊓ U : Submodule ℝ (SymFrobSpace E)) = n * (n + 5) / 2 + 1 := by omega
  have hUF_mem : (∑ i, lam i • symFrobVec (y₀ (idxY i))) ∈ U := by
    simpa [sub_add_cancel] using U.add_mem hVAF.2 hp₀_U
  have hUF : sndLin (∑ i, lam i • symFrobVec (y₀ (idxY i))) = 0 := hUF_mem
  have hmat_eq : ∑ i, lam i • symRankOne (y₀ (idxY i)) = ∑ j, mu j • symRankOne (z₀ (idxZ j)) := by
    simpa only [map_sum, map_smul, hfst] using congrArg fstLin hEqF
  have hsum_y : ∑ i, lam i • y₀ (idxY i) = 0 := by simpa only [map_sum, map_smul, hsnd] using hUF
  have hsum_z : ∑ j, mu j • z₀ (idxZ j) = 0 := by
    simpa only [map_sum, map_smul, hsnd] using (congrArg sndLin hEqF.symm).trans hUF
  exact ⟨N, M, fun i ↦ y₀ (idxY i), fun j ↦ z₀ (idxZ j), lam, mu, hN, hM, hdim ▸ hcard,
    fun i ↦ hy₀ (idxY i), fun j ↦ hz₀ (idxZ j), hlam, hmu,
    rankOne_eq_of_sum_symRankOne_eq hmat_eq, hsum_y, hsum_z⟩

private lemma reduce_sym_decomp_unit [Nontrivial E] {PY PZ : E → Prop}
    {N₀ M₀ : ℕ} {y₀ : Fin N₀ → E} {z₀ : Fin M₀ → E} {lam₀ : Fin N₀ → ℝ} {mu₀ : Fin M₀ → ℝ}
    (hN₀ : 0 < N₀) (hM₀ : 0 < M₀) (hy₀ : ∀ i, PY (y₀ i)) (hz₀ : ∀ j, PZ (z₀ j))
    (hy_norm : ∀ i, ‖y₀ i‖ = 1) (hz_norm : ∀ j, ‖z₀ j‖ = 1)
    (hlam₀ : ∀ i, 0 < lam₀ i) (hmu₀ : ∀ j, 0 < mu₀ j)
    (hEq₀ : ∀ x : E, ∑ i, (lam₀ i * ⟪x, y₀ i⟫_ℝ) • y₀ i = ∑ j, (mu₀ j * ⟪x, z₀ j⟫_ℝ) • z₀ j)
    (hsum_eq : ∑ i, lam₀ i = ∑ j, mu₀ j) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 + 1 ∧
      (∀ i, PY (y i)) ∧ (∀ j, PZ (z j)) ∧ (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) := by
  let n := Module.finrank ℝ E; let d := n * (n + 1) / 2
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  let idV : SymMatSpace E := idSymVec E
  have hidV_norm : ⟪idV, idV⟫_ℝ = (n : ℝ) := inner_idSymVec_self
  have hidV_ne : idV ≠ 0 := fun h0 ↦ hn_ne (by rw [h0, inner_zero_left] at hidV_norm; linarith)
  let p₀ : SymMatSpace E := (n : ℝ)⁻¹ • idV
  have hp₀_id : ⟪idV, p₀⟫_ℝ = 1 := by rw [real_inner_smul_right, hidV_norm, inv_mul_cancel₀ hn_ne]
  let VH : Submodule ℝ (SymMatSpace E) := (Submodule.span ℝ {idV})ᗮ
  have hmem_VH (u : E) (hu : ‖u‖ = 1) : symRankOne u - p₀ ∈ VH := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, hp₀_id, sub_eq_zero,
      inner_idSymVec_symRankOne, hu, one_pow]
  obtain ⟨N, M, idxY, idxZ, lam, mu, hN, hM, hcard, hlam, hmu, hmat_eq, -⟩ :=
    helly_pos_comb_on_mk p₀ le_rfl hN₀ hM₀ (fun i ↦ symRankOne (y₀ i))
      (fun j ↦ symRankOne (z₀ j)) hlam₀ hmu₀ hsum_eq
      (fun i ↦ hmem_VH _ (hy_norm i)) (fun j ↦ hmem_VH _ (hz_norm j))
      (symRankOne_weighted_eq (∑ k, lam₀ k) hEq₀)
      (comb_mem_orthogonal_span hN₀ hp₀_id _ (fun i ↦ hmem_VH _ (hy_norm i)) hlam₀)
  have hsum_VH : 1 + Module.finrank ℝ VH = d := by
    have h := (Submodule.span ℝ {idV}).finrank_add_finrank_orthogonal
    rwa [finrank_span_singleton hidV_ne, finrank_symMatSpace (E := E)] at h
  have hdim : 2 * (Module.finrank ℝ VH + 1) - Module.finrank ℝ VH = d + 1 := by omega
  exact ⟨N, M, fun i ↦ y₀ (idxY i), fun j ↦ z₀ (idxZ j), lam, mu, hN, hM, hdim ▸ hcard,
    fun i ↦ hy₀ (idxY i), fun j ↦ hz₀ (idxZ j), hlam, hmu,
    rankOne_eq_of_sum_symRankOne_eq hmat_eq⟩

end SymFrobHelpers

/-! ### General Inner/Outer Convex Bodies Around the Euclidean Ball -/

section ThmEuclidean2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma sum_mul_inner_quad_eq {N M : ℕ} {y : Fin N → E} {z : Fin M → E}
    {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j)
    (A : E →ₗ[ℝ] E) :
    ∑ i, lam i * ⟪y i, A (y i)⟫_ℝ = ∑ j, mu j * ⟪z j, A (z j)⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ E
  have hside (L : ℕ) (u : Fin L → E) (wt : Fin L → ℝ) :
      ∑ k : Fin (Module.finrank ℝ E), ⟪B k, A (∑ i, (wt i * ⟪B k, u i⟫_ℝ) • u i)⟫_ℝ =
        ∑ i, wt i * ⟪u i, A (u i)⟫_ℝ := by
    simp only [map_sum, map_smul, inner_sum, real_inner_smul_right]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∑ k, wt i * ⟪B k, u i⟫_ℝ * ⟪B k, A (u i)⟫_ℝ =
        wt i * ∑ k, ⟪u i, B k⟫_ℝ * ⟪B k, A (u i)⟫_ℝ := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_comm (B k) (u i)]; ring
    rw [hmul, B.sum_inner_mul_inner]
  have hcongr : ∑ k, ⟪B k, A (∑ i, (lam i * ⟪B k, y i⟫_ℝ) • y i)⟫_ℝ =
      ∑ k, ⟪B k, A (∑ j, (mu j * ⟪B k, z j⟫_ℝ) • z j)⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hEq (B k)]
  linarith [hside N y lam, hside M z mu]

private lemma exists_le_of_weighted_sum_eq {N M : ℕ} (hN : 0 < N) (hM : 0 < M)
    {Wy : Fin N → ℝ} {Wz : Fin M → ℝ} (hWy : ∀ i, 0 < Wy i) (hWz : ∀ j, 0 < Wz j)
    (hsum : ∑ i, Wy i = ∑ j, Wz j) (fy : Fin N → ℝ) (fz : Fin M → ℝ)
    (hval : ∑ i, Wy i * fy i = ∑ j, Wz j * fz j) :
    ∃ (i₀ : Fin N) (j₀ : Fin M), fy i₀ ≤ fz j₀ := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ fy ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ fz ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hS : 0 < ∑ i, Wy i := Finset.sum_pos (fun i _ ↦ hWy i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hlow : (∑ i, Wy i) * fy i₀ ≤ ∑ i, Wy i * fy i := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hi₀ i (Finset.mem_univ i)) (hWy i).le
  have hhigh : ∑ j, Wz j * fz j ≤ (∑ i, Wy i) * fz j₀ := by
    rw [hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j)) (hWz j).le
  exact ⟨i₀, j₀, le_of_mul_le_mul_left (by linarith) hS⟩

private lemma isConvexBody_smul_pos {L : Set E} (hL : Convex.IsConvexBody L) {r : ℝ}
    (hr : 0 < r) : Convex.IsConvexBody (r • L) := by
  let T : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E r hr.ne'
  have hT : (T : E → E) '' L = r • L := Set.image_smul
  exact hT ▸ isConvexBody_image_linearEquiv T hL

omit [FiniteDimensional ℝ E] in
private lemma vadd_smul_neg_vadd_eq (u p : E) (a : ℝ) (S : Set E) :
    (u + a • p) +ᵥ (a • ((-p) +ᵥ S)) = u +ᵥ (a • S) := by
  ext x; simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]; constructor
  · rintro ⟨w₁, ⟨w₂, ⟨s, hs, hw₂⟩, hw₁⟩, hx⟩
    exact ⟨a • s, ⟨s, hs, rfl⟩, by rw [← hx, ← hw₁, ← hw₂, smul_add, smul_neg]; abel⟩
  · rintro ⟨w, ⟨s, hs, hw⟩, hx⟩
    exact ⟨a • (-p + s), ⟨-p + s, ⟨s, hs, rfl⟩, rfl⟩,
      by rw [← hx, ← hw, smul_add, smul_neg]; abel⟩

private lemma thm_euclidean2_one_imp_three [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (h_in : c +ᵥ (r • L₁) ⊆ closedBall (0 : E) 1)
    (h_out : closedBall (0 : E) 1 ⊆ d +ᵥ (R • L₂))
    (hopt : IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ c d r R) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧
      (∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁))) ∧
      (∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂))) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
      ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 := by
  obtain ⟨p₁, hp₁⟩ := hL₁.nonempty_interior; obtain ⟨p₂, hp₂⟩ := hL₂.nonempty_interior
  let L₁' : Set E := (-p₁) +ᵥ L₁; let L₂' : Set E := (-p₂) +ᵥ L₂
  let c' : E := c + r • p₁; let d' : E := d + R • p₂
  have h0L₁' : (0 : E) ∈ interior L₁' := by
    rw [show L₁' = (-p₁) +ᵥ L₁ from rfl, interior_vadd]; exact ⟨p₁, hp₁, by simp⟩
  have h0L₂' : (0 : E) ∈ interior L₂' := by
    rw [show L₂' = (-p₂) +ᵥ L₂ from rfl, interior_vadd]; exact ⟨p₂, hp₂, by simp⟩
  have hc'_eq : c' +ᵥ (r • L₁') = c +ᵥ (r • L₁) := vadd_smul_neg_vadd_eq c p₁ r L₁
  have hd'_eq : d' +ᵥ (R • L₂') = d +ᵥ (R • L₂) := vadd_smul_neg_vadd_eq d p₂ R L₂
  have hopt' : IsAffinelyOptimal (closedBall (0 : E) 1) L₁' L₂' c' d' r R := by
    obtain ⟨hr, hR, _, _, hall⟩ := isAffinelyOptimal_iff.mp hopt
    refine isAffinelyOptimal_iff.mpr
      ⟨hr, hR, hc'_eq ▸ h_in, hd'_eq ▸ h_out, fun T u v r' R' hr' hR' hs₁ hs₂ ↦ ?_⟩
    have hu : (u - r' • p₁) +ᵥ (r' • L₁) = u +ᵥ (r' • L₁') := by
      simpa [sub_add_cancel] using (vadd_smul_neg_vadd_eq (u - r' • p₁) p₁ r' L₁).symm
    have hv : (v - R' • p₂) +ᵥ (R' • L₂) = v +ᵥ (R' • L₂') := by
      simpa [sub_add_cancel] using (vadd_smul_neg_vadd_eq (v - R' • p₂) p₂ R' L₂).symm
    exact hall T (u - r' • p₁) (v - R' • p₂) r' R' hr' hR' (hu ▸ hs₁) (hv ▸ hs₂)
  obtain ⟨N, M, y, a, z, b, lam, mu, hN, hM, -, hcp₁, hcp₂, hlam, hmu, hop, hsa, hsb, -⟩ :=
    thm_generaldecomp_ader (Convex.isConvexBody_closedBall (0 : E) one_pos)
      (hL₁.vadd (-p₁)) (hL₂.vadd (-p₂)) h0L₁' h0L₂' hopt'
  have hy_spec (i : Fin N) : y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁)) ∧
      ∃ α : ℝ, 0 < α ∧ a i = α • y i := by
    obtain ⟨hy_fr, hy_norm, -, α, hα, ha_eq⟩ :=
      (isContactPair_closedBall_zero_iff one_pos (Or.inr h_in)).mp (hc'_eq ▸ hcp₁ i).symm
    rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : E) one_ne_zero] at hy_norm
    exact ⟨⟨hy_norm, hy_fr⟩, α, hα, ha_eq⟩
  have hz_spec (j : Fin M) : z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂)) ∧
      ∃ β : ℝ, 0 < β ∧ b j = β • z j := by
    obtain ⟨hz_fr, hz_norm, -, β, hβ, hb_eq⟩ :=
      (isContactPair_closedBall_zero_iff one_pos (Or.inl h_out)).mp (hd'_eq ▸ hcp₂ j).symm
    rw [← mem_sphere_zero_iff_norm, ← frontier_closedBall (0 : E) one_ne_zero] at hz_norm
    exact ⟨⟨hz_norm, hz_fr⟩, β, hβ, hb_eq⟩
  choose α hα_pos ha_eq using fun i ↦ (hy_spec i).2
  choose β hβ_pos hb_eq using fun j ↦ (hz_spec j).2
  exact ⟨N, M, y, z, fun i ↦ lam i * α i, fun j ↦ mu j * β j, hN, hM,
    fun i ↦ (hy_spec i).1, fun j ↦ (hz_spec j).1,
    fun i ↦ mul_pos (hlam i) (hα_pos i), fun j ↦ mul_pos (hmu j) (hβ_pos j),
    fun x ↦ by simpa [ha_eq, hb_eq, real_inner_smul_right, mul_assoc] using hop x,
    by simpa [ha_eq, smul_smul] using hsa, by simpa [hb_eq, smul_smul] using hsb⟩

private lemma thm_euclidean2_two_imp_one_unit {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂)
    (h_in : L₁ ⊆ closedBall (0 : E) 1) (h_out : closedBall (0 : E) 1 ⊆ L₂)
    (hcond : ∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
      ∃ y ∈ frontier (closedBall (0 : E) 1) ∩ frontier L₁,
      ∃ z ∈ frontier (closedBall (0 : E) 1) ∩ frontier L₂,
        ⟪y, A y + v⟫_ℝ ≤ ⟪z, A z + w⟫_ℝ) :
    IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ 0 0 1 1 := by
  by_contra hnot_opt
  rw [isAffinelyOptimal_iff_linearEquiv hL₁.nonempty_interior] at hnot_opt; push Not at hnot_opt
  obtain ⟨T, c₁, d₁, r', R', hr', hR', hs₁, hs₂, hlt⟩ :=
    hnot_opt one_pos one_pos (by simpa using h_in) (by simpa using h_out)
  rw [div_one] at hlt
  let ρ : ℝ := r' / R'
  have hρ_gt1 : 1 < ρ := (one_lt_div hR').mpr ((div_lt_one hr').mp hlt)
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  let T' : E ≃ₗ[ℝ] E := T.trans (LinearEquiv.smulOfNeZero ℝ E R'⁻¹ (inv_ne_zero hR'.ne'))
  have hT'_img : (T' : E → E) '' closedBall (0 : E) 1 =
      R'⁻¹ • ((T : E → E) '' closedBall (0 : E) 1) := by
    ext x; simp only [T', mem_image, mem_smul_set]
    exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨T u, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ ↦ ⟨u, hu, h⟩⟩
  let c' : E := r'⁻¹ • c₁; let d' : E := R'⁻¹ • d₁
  obtain ⟨v, α, hα, hdiag_eq⟩ := exists_diagEllipsoid_eq_of_isEllipsoid T'
  have hE1_in : L₁ ⊆ (-c') +ᵥ ρ⁻¹ • meanEllipsoid v α 1 := fun x hx ↦ by
    have hx_T' : R'⁻¹ • (c₁ +ᵥ (r' • x)) ∈ diagEllipsoid v α := by
      rw [hdiag_eq, hT'_img]
      exact Set.smul_mem_smul_set (hs₁ (Set.vadd_mem_vadd_set (Set.smul_mem_smul_set hx)))
    rw [meanEllipsoid_one]
    refine ⟨ρ⁻¹ • (R'⁻¹ • (c₁ +ᵥ (r' • x))), Set.smul_mem_smul_set hx_T', ?_⟩
    simp only [c', ρ, vadd_eq_add, smul_add, smul_smul]
    rw [show (r' / R')⁻¹ * (R'⁻¹ * r') = 1 by field_simp [hr'.ne', hR'.ne'],
      show (r' / R')⁻¹ * R'⁻¹ = r'⁻¹ by field_simp [hr'.ne', hR'.ne'], one_smul]; abel
  have hE1_out : (-d') +ᵥ (1 : ℝ) • meanEllipsoid v α 1 ⊆ L₂ := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [meanEllipsoid_one, hdiag_eq, hT'_img] at hw; obtain ⟨u, hu, rfl⟩ := hw
    obtain ⟨_, ⟨x, hxL₂, rfl⟩, hEq⟩ := hs₂ hu
    have hEq' : d₁ + R' • x = u := by simpa [vadd_eq_add] using hEq
    have hx_eq : -d' + R'⁻¹ • u = x := by
      simp only [d', ← hEq', smul_add, smul_smul, inv_mul_cancel₀ hR'.ne', one_smul]; abel
    simpa [one_smul, vadd_eq_add, hx_eq] using hxL₂
  obtain ⟨C₀, _, hC₀_bd⟩ := inner_diagOp_bound v hα
  let C : ℝ := max 2 (C₀ * ‖d'‖ ^ 2 + 1)
  have hC_pos : 0 < C := zero_lt_two.trans_le (le_max_left _ _)
  have hρ_inv2_pos : 0 < ρ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
  have hρ_inv2_lt1 : ρ ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hρ_gt1 (by norm_num)
  let lam : ℝ := (1 - ρ ^ (-2 : ℝ)) / (2 * C)
  have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hρ_inv2_lt1) (by positivity)
  have hlam_Icc : lam ∈ Icc (0 : ℝ) 1 := ⟨hlam_pos.le,
    (div_lt_one (by positivity)).mpr (by linarith [le_max_left 2 (C₀ * ‖d'‖ ^ 2 + 1)]) |>.le⟩
  choose μ hμ_mem hμ_low hμ_up using fun i ↦
    exists_mu_meanEllipsoid (mul_pos (div_pos (inv_pos.mpr hρ_pos) one_pos) (hα i)) hlam_Icc
  obtain ⟨hmean_out, hmean_in, -⟩ := thm_general_mean_ellipsoid v 0 (-d') 0 (-c') hα
    one_pos one_pos one_pos (inv_pos.mpr hρ_pos) hlam_Icc hμ_mem hμ_low hμ_up hL₂.convex
    (by simpa using h_out) hE1_out (fun x hx ↦ ⟨by simpa using h_in hx, hE1_in hx⟩)
  let c_lam : E := -(∑ i, ((1 - μ i) * ⟪(0 : E), v i⟫_ℝ + μ i * ⟪-c', v i⟫_ℝ) • v i)
  let S_lam : E →ₗ[ℝ] E := diagOp v (fun i ↦ ((α i ^ lam) ^ 2)⁻¹)
  let A_lam : E →ₗ[ℝ] E := LinearMap.id - S_lam
  obtain ⟨hS_sym, hS_pos, hElam_eq, -⟩ :=
    diagEllipsoid_eq_setOf_inner_le_one v (fun i ↦ Real.rpow_pos_of_pos (hα i) lam)
  have hS_nonneg (x : E) : 0 ≤ ⟪x, S_lam x⟫_ℝ := by
    rcases eq_or_ne x 0 with rfl | hx; · simp
    exact (hS_pos x hx).le
  have hquad_id (u s : E) : ⟪u, u⟫_ℝ - ⟪u + s, S_lam (u + s)⟫_ℝ =
      ⟪u, A_lam u + (-(2 : ℝ) • S_lam s)⟫_ℝ - ⟪s, S_lam s⟫_ℝ := by
    have hsu : ⟪s, S_lam u⟫_ℝ = ⟪u, S_lam s⟫_ℝ := by rw [← hS_sym s u, real_inner_comm]
    have hAu : A_lam u = u - S_lam u := rfl
    rw [hAu, map_add, inner_add_left, inner_add_right, inner_add_right, inner_add_right,
      inner_sub_right, real_inner_smul_right, hsu]; ring
  have h_incl_in : ∀ y ∈ L₁, ⟪y + c_lam, S_lam (y + c_lam)⟫_ℝ ≤ ρ ^ (-2 * lam) := fun y hy ↦ by
    obtain ⟨_, ⟨w, hw, rfl⟩, hy_eq⟩ := hmean_in hy
    have hw_S : ⟪w, S_lam w⟫_ℝ ≤ 1 := by rw [meanEllipsoid_def, hElam_eq] at hw; exact hw
    have hyc : y + c_lam = (ρ⁻¹ ^ lam) • w := by
      have h1 : -c_lam + (1 ^ (1 - lam) * ρ⁻¹ ^ lam) • w = y := by
        simpa [c_lam, vadd_eq_add] using hy_eq
      rw [Real.one_rpow, one_mul] at h1; rw [← h1]; abel
    have hrpow_inv : (ρ⁻¹ ^ lam) ^ 2 = ρ ^ (-2 * lam) := by
      rw [Real.inv_rpow hρ_pos.le, inv_pow, ← Real.rpow_natCast, Nat.cast_ofNat,
        ← Real.rpow_mul hρ_pos.le, ← Real.rpow_neg hρ_pos.le]; ring_nf
    rw [hyc, map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, hrpow_inv]
    exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hρ_pos _).le hw_S
  have hElam_sub_L₂ : meanEllipsoid v α lam ⊆ (lam • d') +ᵥ L₂ := fun x hx ↦
    ⟨(-(lam • d')) +ᵥ x, by simpa [vadd_eq_add] using hmean_out ⟨x, by simpa using hx, rfl⟩,
      by simp [vadd_eq_add]⟩
  have h_incl_out : ∀ z ∈ frontier L₂, 1 ≤ ⟪z + lam • d', S_lam (z + lam • d')⟫_ℝ := fun z hz ↦ by
    by_contra! hlt1
    have hopen : IsOpen {w : E | ⟪w, S_lam w⟫_ℝ < 1} :=
      isOpen_lt (continuous_id.inner S_lam.toContinuousLinearMap.continuous) continuous_const
    have hsub : {w : E | ⟪w, S_lam w⟫_ℝ < 1} ⊆ (lam • d') +ᵥ L₂ := fun w hw ↦ by
      have hw' : ⟪w, S_lam w⟫_ℝ < 1 := hw
      exact hElam_sub_L₂ (by rw [meanEllipsoid_def, hElam_eq]; exact hw'.le)
    have hint := interior_maximal hsub hopen hlt1
    rw [interior_vadd] at hint; obtain ⟨q, hq, hq_eq⟩ := hint
    have hq_eq' : lam • d' + q = z + lam • d' := hq_eq
    have hqz : q = z := calc
      q = (lam • d' + q) - lam • d' := by abel
      _ = (z + lam • d') - lam • d' := by rw [hq_eq']
      _ = z := by abel
    exact hz.2 (hqz ▸ hq)
  have hA_sym : A_lam.IsSymmetric := fun x y ↦ by
    change ⟪x - S_lam x, y⟫_ℝ = ⟪x, y - S_lam y⟫_ℝ
    rw [inner_sub_left, inner_sub_right, hS_sym x y]
  let v_lam : E := -(2 : ℝ) • S_lam c_lam; let w_lam : E := -(2 : ℝ) • S_lam (lam • d')
  obtain ⟨y, ⟨hy_B, hy_L₁⟩, z, ⟨hz_B, hz_L₂⟩, hineq⟩ := hcond A_lam hA_sym v_lam w_lam
  have hy_norm : ⟪y, y⟫_ℝ = 1 := by
    rw [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hy_B
    rw [real_inner_self_eq_norm_sq, hy_B, one_pow]
  have hz_norm : ⟪z, z⟫_ℝ = 1 := by
    rw [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hz_B
    rw [real_inner_self_eq_norm_sq, hz_B, one_pow]
  have hy_low : 1 - ρ ^ (-2 * lam) ≤ ⟪y, A_lam y + v_lam⟫_ℝ := by
    linarith [h_incl_in y (hL₁.isCompact.isClosed.frontier_subset hy_L₁),
      hquad_id y c_lam, hS_nonneg c_lam]
  have hz_high : ⟪z, A_lam z + w_lam⟫_ℝ ≤ C * lam ^ 2 := by
    have hsc : ⟪lam • d', S_lam (lam • d')⟫_ℝ = lam ^ 2 * ⟪d', S_lam d'⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    have hd_bd : ⟪d', S_lam d'⟫_ℝ ≤ C :=
      (hC₀_bd lam hlam_Icc d').trans (by linarith [le_max_right 2 (C₀ * ‖d'‖ ^ 2 + 1)])
    nlinarith [h_incl_out z hz_L₂, hquad_id z (lam • d'), sq_nonneg lam]
  have hconc : (1 - ρ ^ (-2 : ℝ)) * lam ≤ 1 - ρ ^ (-2 * lam) := by
    have hr := rpow_le_one_sub_add_mul hρ_inv2_pos hlam_Icc
    rw [← Real.rpow_mul hρ_pos.le] at hr; linarith
  have hstrict : C * lam ^ 2 < (1 - ρ ^ (-2 : ℝ)) * lam := by
    rw [show C * lam ^ 2 = ((1 - ρ ^ (-2 : ℝ)) * lam) / 2 by dsimp [lam]; field_simp [hC_pos.ne']]
    exact half_lt_self (mul_pos (sub_pos.mpr hρ_inv2_lt1) hlam_pos)
  linarith

/-- Any rank-one contact decomposition around the Euclidean unit ball satisfies
`∑ i, lam i = ∑ j, mu j`. -/
theorem thm_euclidean2_sum_weights {L₁ L₂ : Set E} {c d : E} {r R : ℝ}
    {N M : ℕ} {y : Fin N → E} {z : Fin M → E} {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hy : ∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁)))
    (hz : ∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂)))
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) :
    ∑ i, lam i = ∑ j, mu j := by
  have htr := sum_mul_inner_eq_of_sum_rankOne_eq hEq
  have h1 {p : E} (hp : p ∈ frontier (closedBall (0 : E) 1)) : ⟪p, p⟫_ℝ = 1 := by
    rw [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hp
    rw [real_inner_self_eq_norm_sq, hp, one_pow]
  simp only [fun i ↦ h1 (hy i).1, fun j ↦ h1 (hz j).1, mul_one] at htr; exact htr

/-- Complete characterization of affinely-optimal containment chains
`c +ᵥ r • L₁ ⊆ closedBall 0 1 ⊆ d +ᵥ R • L₂` around the Euclidean unit ball. -/
theorem thm_euclidean2 [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h_in : c +ᵥ (r • L₁) ⊆ closedBall (0 : E) 1)
    (h_out : closedBall (0 : E) 1 ⊆ d +ᵥ (R • L₂)) :
    [ IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ c d r R,
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
        ∃ y ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁)),
        ∃ z ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂)),
          ⟪y, A y + v⟫_ℝ ≤ ⟪z, A z + w⟫_ℝ,
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁))) ∧
        (∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
        ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 ].TFAE := by
  tfae_have 1 → 3 := thm_euclidean2_one_imp_three hL₁ hL₂ h_in h_out
  tfae_have 3 → 2 := by
    rintro ⟨N, M, y, z, lam, mu, hN, hM, hy, hz, hlam, hmu, hEq, hby, hbz⟩ A _ v w
    have hlin {L : ℕ} {u : Fin L → E} {wt : Fin L → ℝ} (h0 : ∑ i, wt i • u i = 0) (q : E) :
        ∑ i, wt i * ⟪u i, q⟫_ℝ = 0 := by
      simpa [sum_inner, real_inner_smul_left] using (by rw [h0, inner_zero_left] :
        ⟪∑ i, wt i • u i, q⟫_ℝ = 0)
    obtain ⟨i₀, j₀, hineq⟩ := exists_le_of_weighted_sum_eq hN hM hlam hmu
      (thm_euclidean2_sum_weights hy hz hEq)
      (fun i ↦ ⟪y i, A (y i) + v⟫_ℝ) (fun j ↦ ⟪z j, A (z j) + w⟫_ℝ) (by
        simp only [inner_add_right, mul_add, Finset.sum_add_distrib,
          sum_mul_inner_quad_eq hEq A, hlin hby v, hlin hbz w])
    exact ⟨y i₀, hy i₀, z j₀, hz j₀, hineq⟩
  tfae_have 2 → 1 := fun hcond ↦
    (isAffinelyOptimal_vadd_smul_iff (closedBall (0 : E) 1) L₁ L₂ hr hR).mpr <|
      thm_euclidean2_two_imp_one_unit ((isConvexBody_smul_pos hL₁ hr).vadd c)
        ((isConvexBody_smul_pos hL₂ hR).vadd d) h_in h_out hcond
  tfae_finish

/-- Equivalence of affine optimality and the quadratic-linear contact inequality around the
Euclidean unit ball. -/
theorem thm_euclidean2_one_iff_two [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h_in : c +ᵥ (r • L₁) ⊆ closedBall (0 : E) 1)
    (h_out : closedBall (0 : E) 1 ⊆ d +ᵥ (R • L₂)) :
    IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ c d r R ↔
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
        ∃ y ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁)),
        ∃ z ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂)),
          ⟪y, A y + v⟫_ℝ ≤ ⟪z, A z + w⟫_ℝ :=
  (thm_euclidean2 hL₁ hL₂ hr hR h_in h_out).out 1 2

/-- Equivalence of the quadratic-linear contact inequality and the balanced rank-one decomposition
around the Euclidean unit ball. -/
theorem thm_euclidean2_two_iff_three [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h_in : c +ᵥ (r • L₁) ⊆ closedBall (0 : E) 1)
    (h_out : closedBall (0 : E) 1 ⊆ d +ᵥ (R • L₂)) :
    (∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
      ∃ y ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁)),
      ∃ z ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂)),
        ⟪y, A y + v⟫_ℝ ≤ ⟪z, A z + w⟫_ℝ) ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁))) ∧
        (∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
        ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 :=
  (thm_euclidean2 hL₁ hL₂ hr hR h_in h_out).out 2 3

/-- Equivalence of affine optimality and the balanced rank-one contact decomposition around the
Euclidean unit ball. -/
theorem thm_euclidean2_one_iff_three [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) (h_in : c +ᵥ (r • L₁) ⊆ closedBall (0 : E) 1)
    (h_out : closedBall (0 : E) 1 ⊆ d +ᵥ (R • L₂)) :
    IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ c d r R ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁))) ∧
        (∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
        ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 :=
  (thm_euclidean2 hL₁ hL₂ hr hR h_in h_out).out 1 3

/-- Existence of a balanced contact decomposition with `N + M ≤ dim E * (dim E + 5) / 2 + 1` and
`∑ i, lam i = ∑ j, mu j` for an affinely-optimal chain around the Euclidean unit ball. -/
theorem thm_euclidean2_exists_card_le [Nontrivial E] {L₁ L₂ : Set E}
    (hL₁ : Convex.IsConvexBody L₁) (hL₂ : Convex.IsConvexBody L₂) {c d : E} {r R : ℝ}
    (hopt : IsAffinelyOptimal (closedBall (0 : E) 1) L₁ L₂ c d r R) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 5) / 2 + 1 ∧
      (∀ i, y i ∈ frontier (closedBall (0 : E) 1) ∩ frontier (c +ᵥ (r • L₁))) ∧
      (∀ j, z j ∈ frontier (closedBall (0 : E) 1) ∩ frontier (d +ᵥ (R • L₂))) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
      ∑ i, lam i • y i = 0 ∧ ∑ j, mu j • z j = 0 ∧ ∑ i, lam i = ∑ j, mu j := by
  obtain ⟨_, _, h_in, h_out, _⟩ := isAffinelyOptimal_iff.mp hopt
  obtain ⟨N₀, M₀, y₀, z₀, lam₀, mu₀, hN₀, hM₀, hy₀, hz₀, hlam₀, hmu₀, hEq₀, hby₀, hbz₀⟩ :=
    thm_euclidean2_one_imp_three hL₁ hL₂ h_in h_out hopt
  have hnorm {p : E} (hp : p ∈ frontier (closedBall (0 : E) 1)) : ‖p‖ = 1 := by
    rwa [frontier_closedBall (0 : E) one_ne_zero, mem_sphere_zero_iff_norm] at hp
  obtain ⟨N, M, y, z, lam, mu, hN, hM, hcard, hy, hz, hlam, hmu, hEq, hby, hbz⟩ :=
    reduce_sym_decomp_with_barycenter hN₀ hM₀ hy₀ hz₀ (fun i ↦ hnorm (hy₀ i).1)
      (fun j ↦ hnorm (hz₀ j).1) hlam₀ hmu₀ hEq₀ hby₀ hbz₀ (thm_euclidean2_sum_weights hy₀ hz₀ hEq₀)
  exact ⟨N, M, y, z, lam, mu, hN, hM, hcard, hy, hz, hlam, hmu, hEq, hby, hbz,
    thm_euclidean2_sum_weights hy hz hEq⟩

end ThmEuclidean2

/-! ### Banach–Mazur Distance Position to the Euclidean Ball -/

section ThmEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_frontier_vadd_smul_iff [NormedSpace ℝ E] (S : Set E) (u : E) {s : ℝ}
    (hs : 0 < s) (p : E) :
    p ∈ frontier (u +ᵥ (s • S)) ↔ s⁻¹ • (p - u) ∈ frontier S := by
  let h : E ≃ₜ E := (Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft u)
  have hh (q : E) : h q = u + s • q := rfl
  have himg : u +ᵥ (s • S) = h '' S := by
    ext z; simp only [mem_image, hh, mem_vadd_set, mem_smul_set, vadd_eq_add]; constructor
    · rintro ⟨w, ⟨q, hq, hw⟩, hz⟩; exact ⟨q, hq, by rw [← hz, ← hw]⟩
    · rintro ⟨q, hq, hz⟩; exact ⟨s • q, ⟨q, hq, rfl⟩, hz⟩
  rw [himg, ← h.image_frontier]; constructor
  · rintro ⟨q, hq, hp⟩
    have hq_eq : s⁻¹ • (p - u) = q := by
      rw [← hp, hh, add_sub_cancel_left, inv_smul_smul₀ hs.ne']
    exact hq_eq ▸ hq
  · intro hp; exact ⟨s⁻¹ • (p - u), hp, by rw [hh, smul_inv_smul₀ hs.ne', add_sub_cancel]⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma norm_sub_eq_of_mem_frontier_vadd_smul_ball [NormedSpace ℝ E]
    (u : E) {s : ℝ} (hs : 0 < s) {p : E}
    (hp : p ∈ frontier (u +ᵥ (s • closedBall (0 : E) 1))) : ‖p - u‖ = s := by
  rw [mem_frontier_vadd_smul_iff _ u hs, frontier_closedBall (0 : E) one_ne_zero,
    mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
    inv_mul_eq_one₀ hs.ne'] at hp
  exact hp.symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma mem_frontier_inv_chain_iff [NormedSpace ℝ E] (K : Set E) (u : E) {s : ℝ}
    (hs : 0 < s) (p : E) :
    p ∈ frontier K ∩ frontier (u +ᵥ (s • closedBall (0 : E) 1)) ↔
      s⁻¹ • (p - u) ∈ frontier (closedBall (0 : E) 1) ∩
        frontier ((0 : E) +ᵥ ((1 : ℝ) • (s⁻¹ • ((-u) +ᵥ K)))) := by
  have hK_eq : u +ᵥ (s • (s⁻¹ • ((-u) +ᵥ K))) = K := by
    ext z; simp only [mem_vadd_set, mem_smul_set, vadd_eq_add]; constructor
    · rintro ⟨w₁, ⟨w₂, ⟨k, ⟨k₀, hk₀, hkk⟩, hw₂⟩, hw₁⟩, hz⟩
      have hk_eq : k₀ = z := by
        rw [← hz, ← hw₁, ← hw₂, ← hkk, smul_inv_smul₀ hs.ne', add_neg_cancel_left]
      exact hk_eq ▸ hk₀
    · intro hz
      exact ⟨s • (s⁻¹ • (-u + z)), ⟨s⁻¹ • (-u + z), ⟨-u + z, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩,
        by rw [smul_inv_smul₀ hs.ne', add_neg_cancel_left]⟩
  rw [zero_vadd, one_smul, mem_inter_iff, mem_inter_iff,
    ← mem_frontier_vadd_smul_iff (closedBall (0 : E) 1) u hs p,
    ← mem_frontier_vadd_smul_iff (s⁻¹ • ((-u) +ᵥ K)) u hs p, hK_eq, and_comm]

omit [FiniteDimensional ℝ E] in
private lemma sum_rankOne_scale {L : ℕ} (u : Fin L → E) (wt : Fin L → ℝ) {s : ℝ} (hs : s ≠ 0)
    (x : E) : ∑ i, ((s⁻¹ ^ 2 * wt i) * ⟪x, s • u i⟫_ℝ) • (s • u i) =
      ∑ i, (wt i * ⟪x, u i⟫_ℝ) • u i :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_right, smul_smul]; congr 1; field_simp [hs]

omit [FiniteDimensional ℝ E] in
private lemma sum_bary_scale {L : ℕ} (u : Fin L → E) (wt : Fin L → ℝ) {s : ℝ} (hs : s ≠ 0)
    (h0 : ∑ i, wt i • u i = 0) : ∑ i, (s⁻¹ ^ 2 * wt i) • (s • u i) = 0 := by
  have h1 : ∑ i, (s⁻¹ ^ 2 * wt i) • (s • u i) = s⁻¹ • ∑ i, wt i • u i := by
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul]; congr 1; field_simp [hs]
  rw [h1, h0, smul_zero]

omit [FiniteDimensional ℝ E] in
private lemma inv_chain_inclusions {K : Set E} {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    (0 : E) +ᵥ ((1 : ℝ) • (R⁻¹ • ((-d) +ᵥ K))) ⊆ closedBall (0 : E) 1 ∧
      closedBall (0 : E) 1 ⊆ (0 : E) +ᵥ ((1 : ℝ) • (r⁻¹ • ((-c) +ᵥ K))) := by
  rw [zero_vadd, one_smul, zero_vadd, one_smul]; refine ⟨?_, ?_⟩
  · rintro _ ⟨w, ⟨k, hk, hw⟩, rfl⟩; obtain ⟨v, ⟨q, hq, hv⟩, hk_eq⟩ := h_out hk
    have hq_eq : (fun x : E ↦ R⁻¹ • x) w = q := by
      change R⁻¹ • w = q
      have hw' : -d + k = w := hw
      have hv' : R • q = v := hv
      have hk' : d + v = k := hk_eq
      rw [← hw', ← hk', ← hv', neg_add_cancel_left, inv_smul_smul₀ hR.ne']
    exact hq_eq ▸ hq
  · intro q hq
    refine ⟨-c + (c + r • q), ⟨c + r • q, h_in ⟨r • q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    change r⁻¹ • (-c + (c + r • q)) = q; rw [neg_add_cancel_left, inv_smul_smul₀ hr.ne']

omit [FiniteDimensional ℝ E] in
private lemma inv_decomp_to_euclidean {K : Set E} {c d : E} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R) {N' M' : ℕ} {y' : Fin N' → E} {z' : Fin M' → E}
    {lam' : Fin N' → ℝ} {mu' : Fin M' → ℝ}
    (hy' : ∀ j, y' j ∈ frontier (closedBall (0 : E) 1) ∩
      frontier ((0 : E) +ᵥ ((1 : ℝ) • (R⁻¹ • ((-d) +ᵥ K)))))
    (hz' : ∀ i, z' i ∈ frontier (closedBall (0 : E) 1) ∩
      frontier ((0 : E) +ᵥ ((1 : ℝ) • (r⁻¹ • ((-c) +ᵥ K)))))
    (hlam' : ∀ j, 0 < lam' j) (hmu' : ∀ i, 0 < mu' i)
    (hEq' : ∀ x : E, ∑ j, (lam' j * ⟪x, y' j⟫_ℝ) • y' j = ∑ i, (mu' i * ⟪x, z' i⟫_ℝ) • z' i)
    (hby' : ∑ j, lam' j • y' j = 0) (hbz' : ∑ i, mu' i • z' i = 0) :
    (∀ i, c + r • z' i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
    (∀ j, d + R • y' j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
    (∀ i, 0 < r⁻¹ ^ 2 * mu' i) ∧ (∀ j, 0 < R⁻¹ ^ 2 * lam' j) ∧
    (∀ x : E, ∑ i, ((r⁻¹ ^ 2 * mu' i) * ⟪x, (c + r • z' i) - c⟫_ℝ) • ((c + r • z' i) - c) =
      ∑ j, ((R⁻¹ ^ 2 * lam' j) * ⟪x, (d + R • y' j) - d⟫_ℝ) • ((d + R • y' j) - d)) ∧
    ∑ i, (r⁻¹ ^ 2 * mu' i) • ((c + r • z' i) - c) = 0 ∧
    ∑ j, (R⁻¹ ^ 2 * lam' j) • ((d + R • y' j) - d) = 0 := by
  refine ⟨fun i ↦ (mem_frontier_inv_chain_iff K c hr _).mpr
      (by simpa [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] using hz' i),
    fun j ↦ (mem_frontier_inv_chain_iff K d hR _).mpr
      (by simpa [add_sub_cancel_left, inv_smul_smul₀ hR.ne'] using hy' j),
    fun i ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr hr)) (hmu' i),
    fun j ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr hR)) (hlam' j), fun x ↦ ?_,
    by simp only [add_sub_cancel_left]; exact sum_bary_scale z' mu' hr.ne' hbz',
    by simp only [add_sub_cancel_left]; exact sum_bary_scale y' lam' hR.ne' hby'⟩
  simp only [add_sub_cancel_left]
  rw [sum_rankOne_scale z' mu' hr.ne', sum_rankOne_scale y' lam' hR.ne', hEq' x]

private lemma banachMazurDist_toReal_ball_iff [Nontrivial E] {K : Set E}
    (hK : Convex.IsConvexBody K) {c d : E} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r ↔
      IsAffinelyOptimal (closedBall (0 : E) 1) (R⁻¹ • ((-d) +ᵥ K)) (r⁻¹ • ((-c) +ᵥ K)) 0 0 1 1 := by
  rw [← isAffinelyOptimal_ball_inv_iff hK hr hR h_in h_out]
  have hB_int : (interior (ConvexBody.closedBall (0 : E) 1 zero_le_one : Set E)).Nonempty := by
    rw [ConvexBody.coe_closedBall]
    exact (Convex.isConvexBody_closedBall (0 : E) one_pos).nonempty_interior
  have hofReal := ofReal_banachMazurDist_toReal hK.toConvexBody
    (ConvexBody.closedBall (0 : E) 1 zero_le_one) hK.nonempty_interior hB_int
  exact ⟨fun h ↦ by rw [← hofReal, h],
    fun h ↦ by rw [h, ENNReal.toReal_ofReal (div_pos hR hr).le]⟩

/-- Any rank-one contact decomposition of `K` between `c +ᵥ r • closedBall 0 1` and
`d +ᵥ R • closedBall 0 1` satisfies `r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j`. -/
theorem thm_euclidean_sum_weights {K : Set E} {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    {N M : ℕ} {y : Fin N → E} {z : Fin M → E} {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hy : ∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1)))
    (hz : ∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)))
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
      ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) :
    r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have htr := sum_mul_inner_eq_of_sum_rankOne_eq hEq
  have hy_sq (i : Fin N) : ⟪y i - c, y i - c⟫_ℝ = r ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_eq_of_mem_frontier_vadd_smul_ball c hr (hy i).2]
  have hz_sq (j : Fin M) : ⟪z j - d, z j - d⟫_ℝ = R ^ 2 := by
    rw [real_inner_self_eq_norm_sq, norm_sub_eq_of_mem_frontier_vadd_smul_ball d hR_pos (hz j).2]
  simp only [hy_sq, hz_sq, ← Finset.sum_mul] at htr; linarith

/-- Complete characterization of Banach–Mazur distance positions
`c +ᵥ r • closedBall 0 1 ⊆ K ⊆ d +ᵥ R • closedBall 0 1` of a convex body `K` to the Euclidean
unit ball. -/
theorem thm_euclidean [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    [ (ConvexBody.banachMazurDist hK.toConvexBody
        (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r,
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
        ∃ y ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1)),
        ∃ z ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)),
          ⟪r⁻¹ • (y - c), A (r⁻¹ • (y - c)) + v⟫_ℝ ≤
            ⟪R⁻¹ • (z - d), A (R⁻¹ • (z - d)) + w⟫_ℝ,
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
          ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
        ∑ i, lam i • (y i - c) = 0 ∧ ∑ j, mu j • (z j - d) = 0 ].TFAE := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  let L₁ : Set E := R⁻¹ • ((-d) +ᵥ K); let L₂ : Set E := r⁻¹ • ((-c) +ᵥ K)
  have hL₁ : Convex.IsConvexBody L₁ := isConvexBody_smul_pos (hK.vadd (-d)) (inv_pos.mpr hR_pos)
  have hL₂ : Convex.IsConvexBody L₂ := isConvexBody_smul_pos (hK.vadd (-c)) (inv_pos.mpr hr)
  obtain ⟨hL₁_in, hL₂_out⟩ := inv_chain_inclusions hr hR_pos h_in h_out
  have hsym_neg {A : E →ₗ[ℝ] E} (hA : A.IsSymmetric) : (-A).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hA x y]
  have h2_iff : (∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
      ∃ y ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1)),
      ∃ z ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)),
        ⟪r⁻¹ • (y - c), A (r⁻¹ • (y - c)) + v⟫_ℝ ≤
          ⟪R⁻¹ • (z - d), A (R⁻¹ • (z - d)) + w⟫_ℝ) ↔
      (∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
        ∃ y' ∈ frontier (closedBall (0 : E) 1) ∩ frontier ((0 : E) +ᵥ ((1 : ℝ) • L₁)),
        ∃ z' ∈ frontier (closedBall (0 : E) 1) ∩ frontier ((0 : E) +ᵥ ((1 : ℝ) • L₂)),
          ⟪y', A y' + v⟫_ℝ ≤ ⟪z', A z' + w⟫_ℝ) := by
    refine ⟨fun h A hA v w ↦ ?_, fun h A hA v w ↦ ?_⟩
    · obtain ⟨y, hy, z, hz, hineq⟩ := h (-A) (hsym_neg hA) (-w) (-v)
      simp only [LinearMap.neg_apply, ← neg_add, inner_neg_right, neg_le_neg_iff] at hineq
      exact ⟨R⁻¹ • (z - d), (mem_frontier_inv_chain_iff K d hR_pos z).mp hz,
        r⁻¹ • (y - c), (mem_frontier_inv_chain_iff K c hr y).mp hy, hineq⟩
    · obtain ⟨y', hy', z', hz', hineq⟩ := h (-A) (hsym_neg hA) (-w) (-v)
      simp only [LinearMap.neg_apply, ← neg_add, inner_neg_right, neg_le_neg_iff] at hineq
      exact ⟨c + r • z', (mem_frontier_inv_chain_iff K c hr _).mpr
          (by simpa [L₂, add_sub_cancel_left, inv_smul_smul₀ hr.ne'] using hz'),
        d + R • y', (mem_frontier_inv_chain_iff K d hR_pos _).mpr
          (by simpa [L₁, add_sub_cancel_left, inv_smul_smul₀ hR_pos.ne'] using hy'),
        by simpa [add_sub_cancel_left, inv_smul_smul₀ hr.ne', inv_smul_smul₀ hR_pos.ne']
          using hineq⟩
  have h3_iff : (∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧
      (∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
      (∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
        ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
      ∑ i, lam i • (y i - c) = 0 ∧ ∑ j, mu j • (z j - d) = 0) ↔
      (∃ (N' M' : ℕ) (y' : Fin N' → E) (z' : Fin M' → E) (lam' : Fin N' → ℝ) (mu' : Fin M' → ℝ),
        0 < N' ∧ 0 < M' ∧
        (∀ j, y' j ∈ frontier (closedBall (0 : E) 1) ∩ frontier ((0 : E) +ᵥ ((1 : ℝ) • L₁))) ∧
        (∀ i, z' i ∈ frontier (closedBall (0 : E) 1) ∩ frontier ((0 : E) +ᵥ ((1 : ℝ) • L₂))) ∧
        (∀ j, 0 < lam' j) ∧ (∀ i, 0 < mu' i) ∧
        (∀ x : E, ∑ j, (lam' j * ⟪x, y' j⟫_ℝ) • y' j = ∑ i, (mu' i * ⟪x, z' i⟫_ℝ) • z' i) ∧
        ∑ j, lam' j • y' j = 0 ∧ ∑ i, mu' i • z' i = 0) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨N, M, y, z, lam, mu, hN, hM, hy, hz, hlam, hmu, hEq, hby, hbz⟩
      refine ⟨M, N, fun j ↦ R⁻¹ • (z j - d), fun i ↦ r⁻¹ • (y i - c),
        fun j ↦ R ^ 2 * mu j, fun i ↦ r ^ 2 * lam i, hM, hN,
        fun j ↦ (mem_frontier_inv_chain_iff K d hR_pos (z j)).mp (hz j),
        fun i ↦ (mem_frontier_inv_chain_iff K c hr (y i)).mp (hy i),
        fun j ↦ mul_pos (sq_pos_of_pos hR_pos) (hmu j),
        fun i ↦ mul_pos (sq_pos_of_pos hr) (hlam i), fun x ↦ ?_,
        by simpa [inv_inv] using sum_bary_scale (fun j ↦ z j - d) mu (inv_ne_zero hR_pos.ne') hbz,
        by simpa [inv_inv] using sum_bary_scale (fun i ↦ y i - c) lam (inv_ne_zero hr.ne') hby⟩
      have hL := sum_rankOne_scale (fun j ↦ z j - d) mu (inv_ne_zero hR_pos.ne') x
      have hR' := sum_rankOne_scale (fun i ↦ y i - c) lam (inv_ne_zero hr.ne') x
      simp only [inv_inv] at hL hR'; rw [hL, hR', hEq x]
    · rintro ⟨N', M', y', z', lam', mu', hN', hM', hy', hz', hlam', hmu', hEq', hby', hbz'⟩
      obtain ⟨hy, hz, hlam, hmu, hEq, hby, hbz⟩ :=
        inv_decomp_to_euclidean hr hR_pos hy' hz' hlam' hmu' hEq' hby' hbz'
      exact ⟨M', N', _, _, _, _, hM', hN', hy, hz, hlam, hmu, hEq, hby, hbz⟩
  tfae_have 1 ↔ 2 := (banachMazurDist_toReal_ball_iff hK hr hR_pos h_in h_out).trans <|
    (thm_euclidean2_one_iff_two hL₁ hL₂ one_pos one_pos hL₁_in hL₂_out).trans h2_iff.symm
  tfae_have 2 ↔ 3 := h2_iff.trans <|
    (thm_euclidean2_two_iff_three hL₁ hL₂ one_pos one_pos hL₁_in hL₂_out).trans h3_iff.symm
  tfae_finish

/-- Equivalence of Banach–Mazur optimality and the quadratic-linear contact inequality for a
convex body `K` relative to the Euclidean unit ball. -/
theorem thm_euclidean_one_iff_two [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r ↔
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
        ∃ y ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1)),
        ∃ z ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)),
          ⟪r⁻¹ • (y - c), A (r⁻¹ • (y - c)) + v⟫_ℝ ≤
            ⟪R⁻¹ • (z - d), A (R⁻¹ • (z - d)) + w⟫_ℝ :=
  (thm_euclidean hK hr hR h_in h_out).out 1 2

/-- Equivalence of the quadratic-linear contact inequality and the balanced rank-one decomposition
for a convex body `K` relative to the Euclidean unit ball. -/
theorem thm_euclidean_two_iff_three [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    (∀ A : E →ₗ[ℝ] E, A.IsSymmetric → ∀ v w : E,
      ∃ y ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1)),
      ∃ z ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1)),
        ⟪r⁻¹ • (y - c), A (r⁻¹ • (y - c)) + v⟫_ℝ ≤
          ⟪R⁻¹ • (z - d), A (R⁻¹ • (z - d)) + w⟫_ℝ) ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
          ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
        ∑ i, lam i • (y i - c) = 0 ∧ ∑ j, mu j • (z j - d) = 0 :=
  (thm_euclidean hK hr hR h_in h_out).out 2 3

/-- Equivalence of Banach–Mazur optimality and the balanced rank-one contact decomposition for a
convex body `K` relative to the Euclidean unit ball. -/
theorem thm_euclidean_one_iff_three [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1)) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
          ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
        ∑ i, lam i • (y i - c) = 0 ∧ ∑ j, mu j • (z j - d) = 0 :=
  (thm_euclidean hK hr hR h_in h_out).out 1 3

/-- Existence of a balanced contact decomposition with `N + M ≤ dim E * (dim E + 5) / 2 + 1` and
`r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j` when `K` is in Banach–Mazur optimal position to the
Euclidean unit ball. -/
theorem thm_euclidean_exists_card_le [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    {c d : E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : c +ᵥ (r • closedBall (0 : E) 1) ⊆ K)
    (h_out : K ⊆ d +ᵥ (R • closedBall (0 : E) 1))
    (hdBM : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 5) / 2 + 1 ∧
      (∀ i, y i ∈ frontier K ∩ frontier (c +ᵥ (r • closedBall (0 : E) 1))) ∧
      (∀ j, z j ∈ frontier K ∩ frontier (d +ᵥ (R • closedBall (0 : E) 1))) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i - c⟫_ℝ) • (y i - c) =
        ∑ j, (mu j * ⟪x, z j - d⟫_ℝ) • (z j - d)) ∧
      ∑ i, lam i • (y i - c) = 0 ∧ ∑ j, mu j • (z j - d) = 0 ∧
      r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hopt := (banachMazurDist_toReal_ball_iff hK hr hR_pos h_in h_out).mp hdBM
  obtain ⟨N', M', y', z', lam', mu', hN', hM', hcard, hy', hz', hlam', hmu', hEq', hby', hbz',
      -⟩ := thm_euclidean2_exists_card_le
        (isConvexBody_smul_pos (hK.vadd (-d)) (inv_pos.mpr hR_pos))
        (isConvexBody_smul_pos (hK.vadd (-c)) (inv_pos.mpr hr)) hopt
  obtain ⟨hy, hz, hlam, hmu, hEq, hby, hbz⟩ :=
    inv_decomp_to_euclidean hr hR_pos hy' hz' hlam' hmu' hEq' hby' hbz'
  exact ⟨M', N', _, _, _, _, hM', hN', Nat.add_comm M' N' ▸ hcard, hy, hz, hlam, hmu, hEq, hby,
    hbz, thm_euclidean_sum_weights hr hR hy hz hEq⟩

end ThmEuclidean

/-! ### Origin-Symmetric Ader Characterization and Literal-Wording Counterexample -/

section ThmAderCond

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma norm_eq_of_mem_frontier_smul_ball [NormedSpace ℝ E] {s : ℝ} (hs : 0 < s) {p : E}
    (hp : p ∈ frontier (s • closedBall (0 : E) 1)) : ‖p‖ = s := by
  have hp' : p ∈ frontier ((0 : E) +ᵥ (s • closedBall (0 : E) 1)) := by rwa [zero_vadd]
  simpa using norm_sub_eq_of_mem_frontier_vadd_smul_ball (0 : E) hs hp'

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma neg_mem_frontier_of_neg_eq {S : Set E} (hS : -S = S) {x : E}
    (hx : x ∈ frontier S) : -x ∈ frontier S := by
  have himg (T : Set E) : (Homeomorph.neg E : E → E) '' T = -T := by ext w; simp [Set.mem_neg]
  have hfr := (Homeomorph.neg E).image_frontier S
  rw [himg, himg, hS] at hfr; rw [← hfr]; exact Set.neg_mem_neg.mpr hx

/-- Any Ader contact decomposition of `K` between `r • closedBall 0 1` and `R • closedBall 0 1`
satisfies `r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j`. -/
theorem thm_ader_cond_sum_weights {K : Set E} {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    {N M : ℕ} {y : Fin N → E} {z : Fin M → E} {lam : Fin N → ℝ} {mu : Fin M → ℝ}
    (hy : ∀ i, y i ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1))
    (hz : ∀ j, z j ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1))
    (hEq : ∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) :
    r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j :=
  thm_euclidean_sum_weights (c := (0 : E)) (d := (0 : E)) hr hR
    (fun i ↦ by simpa using hy i) (fun j ↦ by simpa using hz j) (fun x ↦ by simpa using hEq x)

/-- Origin-symmetric Ader characterization of Banach–Mazur distance positions
`r • closedBall 0 1 ⊆ K ⊆ R • closedBall 0 1` (with inner contact radius `r` and outer contact
radius `R`). -/
theorem thm_ader_cond [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hsym : hK.toConvexBody.IsOriginSymmetric) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : r • closedBall (0 : E) 1 ⊆ K) (h_out : K ⊆ R • closedBall (0 : E) 1) :
    [ (ConvexBody.banachMazurDist hK.toConvexBody
        (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r,
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric →
        ∃ y ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1),
        ∃ z ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1),
          ⟪r⁻¹ • y, A (r⁻¹ • y)⟫_ℝ ≤ ⟪R⁻¹ • z, A (R⁻¹ • z)⟫_ℝ,
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1)) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ].TFAE := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  tfae_have 1 → 3 := by
    intro hdBM
    obtain ⟨N, M, y, z, lam, mu, hN, hM, hy, hz, hlam, hmu, hEq, -, -⟩ :=
      (thm_euclidean_one_iff_three hK hr hR (c := (0 : E)) (d := (0 : E))
        (by simpa using h_in) (by simpa using h_out)).mp hdBM
    exact ⟨N, M, y, z, lam, mu, hN, hM, fun i ↦ by simpa using hy i,
      fun j ↦ by simpa using hz j, hlam, hmu, fun x ↦ by simpa using hEq x⟩
  tfae_have 3 → 2 := by
    rintro ⟨N, M, y, z, lam, mu, hN, hM, hy, hz, hlam, hmu, hEq⟩ A _
    obtain ⟨i₀, j₀, hineq⟩ := exists_le_of_weighted_sum_eq hN hM
      (fun i ↦ mul_pos (sq_pos_of_pos hr) (hlam i))
      (fun j ↦ mul_pos (sq_pos_of_pos hR_pos) (hmu j))
      (by simpa [← Finset.mul_sum] using thm_ader_cond_sum_weights hr hR hy hz hEq)
      (fun i ↦ ⟪r⁻¹ • y i, A (r⁻¹ • y i)⟫_ℝ) (fun j ↦ ⟪R⁻¹ • z j, A (R⁻¹ • z j)⟫_ℝ) (by
        have hsc {L : ℕ} (u : Fin L → E) (wt : Fin L → ℝ) {s : ℝ} (hs : s ≠ 0) :
            ∑ i, (s ^ 2 * wt i) * ⟪s⁻¹ • u i, A (s⁻¹ • u i)⟫_ℝ = ∑ i, wt i * ⟪u i, A (u i)⟫_ℝ :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp [hs]
        rw [hsc y lam hr.ne', hsc z mu hR_pos.ne', sum_mul_inner_quad_eq hEq A])
    exact ⟨y i₀, hy i₀, z j₀, hz j₀, hineq⟩
  tfae_have 2 → 1 := by
    intro hcond
    refine (thm_euclidean_one_iff_two hK hr hR (c := (0 : E)) (d := (0 : E))
      (by simpa using h_in) (by simpa using h_out)).mpr fun A hA v w ↦ ?_
    obtain ⟨y, hy, z, hz, hineq⟩ := hcond A hA
    have hnegK : -K = K := by simpa [hK.coe_toConvexBody] using hsym.neg_coe
    have hneg_ball (s : ℝ) : -(s • closedBall (0 : E) 1) = s • closedBall (0 : E) 1 := by
      ext x; simp only [Set.mem_neg, mem_smul_set, mem_closedBall_zero_iff]
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨-u, by simpa using hu, by rw [smul_neg, h, neg_neg]⟩,
        fun ⟨u, hu, h⟩ ↦ ⟨-u, by simpa using hu, by rw [smul_neg, h]⟩⟩
    have hsign (B : E →ₗ[ℝ] E) {s : ℝ} {p : E}
        (hp : p ∈ frontier K ∩ frontier (s • closedBall (0 : E) 1)) (q : E) :
        ∃ p' ∈ frontier K ∩ frontier (s • closedBall (0 : E) 1),
          ⟪s⁻¹ • p', B (s⁻¹ • p') + q⟫_ℝ ≤ ⟪s⁻¹ • p, B (s⁻¹ • p)⟫_ℝ := by
      rcases le_or_gt ⟪s⁻¹ • p, q⟫_ℝ 0 with hle | hgt
      · exact ⟨p, hp, by rw [inner_add_right]; linarith⟩
      · refine ⟨-p, ⟨neg_mem_frontier_of_neg_eq hnegK hp.1,
          neg_mem_frontier_of_neg_eq (hneg_ball s) hp.2⟩, ?_⟩
        rw [smul_neg, map_neg, inner_add_right, inner_neg_left, inner_neg_right, neg_neg,
          inner_neg_left]; linarith
    obtain ⟨y', hy'_fr, hy'_le⟩ := hsign A hy v
    obtain ⟨z', hz'_fr, hz'_le⟩ := hsign (-A) hz (-w)
    have hz'_neg : ⟪R⁻¹ • z, A (R⁻¹ • z)⟫_ℝ ≤ ⟪R⁻¹ • z', A (R⁻¹ • z') + w⟫_ℝ := by
      have hz'_opp := hz'_le
      rw [LinearMap.neg_apply, LinearMap.neg_apply, inner_add_right, inner_neg_right,
        inner_neg_right, inner_neg_right] at hz'_opp
      rw [inner_add_right]; linarith
    refine ⟨y', by simpa using hy'_fr, z', by simpa using hz'_fr, ?_⟩
    simp only [sub_zero]; linarith
  tfae_finish

/-- Equivalence of Banach–Mazur optimality and the homogeneous quadratic contact inequality for an
origin-symmetric convex body `K`. -/
theorem thm_ader_cond_one_iff_two [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hsym : hK.toConvexBody.IsOriginSymmetric) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : r • closedBall (0 : E) 1 ⊆ K) (h_out : K ⊆ R • closedBall (0 : E) 1) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r ↔
      ∀ A : E →ₗ[ℝ] E, A.IsSymmetric →
        ∃ y ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1),
        ∃ z ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1),
          ⟪r⁻¹ • y, A (r⁻¹ • y)⟫_ℝ ≤ ⟪R⁻¹ • z, A (R⁻¹ • z)⟫_ℝ :=
  (thm_ader_cond hK hsym hr hR h_in h_out).out 1 2

/-- Equivalence of the homogeneous quadratic contact inequality and the Ader contact decomposition
for an origin-symmetric convex body `K`. -/
theorem thm_ader_cond_two_iff_three [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hsym : hK.toConvexBody.IsOriginSymmetric) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : r • closedBall (0 : E) 1 ⊆ K) (h_out : K ⊆ R • closedBall (0 : E) 1) :
    (∀ A : E →ₗ[ℝ] E, A.IsSymmetric →
      ∃ y ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1),
      ∃ z ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1),
        ⟪r⁻¹ • y, A (r⁻¹ • y)⟫_ℝ ≤ ⟪R⁻¹ • z, A (R⁻¹ • z)⟫_ℝ) ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1)) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) :=
  (thm_ader_cond hK hsym hr hR h_in h_out).out 2 3

/-- Equivalence of Banach–Mazur optimality and the Ader contact decomposition for an
origin-symmetric convex body `K`. -/
theorem thm_ader_cond_one_iff_three [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hsym : hK.toConvexBody.IsOriginSymmetric) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : r • closedBall (0 : E) 1 ⊆ K) (h_out : K ⊆ R • closedBall (0 : E) 1) :
    (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r ↔
      ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1)) ∧
        (∀ j, z j ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) :=
  (thm_ader_cond hK hsym hr hR h_in h_out).out 1 3

/-- Existence of an Ader contact decomposition with `N + M ≤ dim E * (dim E + 1) / 2 + 1` and
`r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j` for an origin-symmetric convex body `K` in Banach–Mazur
optimal position to the Euclidean unit ball. -/
theorem thm_ader_cond_exists_card_le [Nontrivial E] {K : Set E} (hK : Convex.IsConvexBody K)
    (hsym : hK.toConvexBody.IsOriginSymmetric) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (h_in : r • closedBall (0 : E) 1 ⊆ K) (h_out : K ⊆ R • closedBall (0 : E) 1)
    (hdBM : (ConvexBody.banachMazurDist hK.toConvexBody
      (ConvexBody.closedBall (0 : E) 1 zero_le_one)).toReal = R / r) :
    ∃ (N M : ℕ) (y : Fin N → E) (z : Fin M → E) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
      0 < N ∧ 0 < M ∧ N + M ≤ Module.finrank ℝ E * (Module.finrank ℝ E + 1) / 2 + 1 ∧
      (∀ i, y i ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1)) ∧
      (∀ j, z j ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1)) ∧
      (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
      (∀ x : E, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) ∧
      r ^ 2 * ∑ i, lam i = R ^ 2 * ∑ j, mu j := by
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  obtain ⟨N₀, M₀, y₀, z₀, lam₀, mu₀, hN₀, hM₀, hy₀, hz₀, hlam₀, hmu₀, hEq₀⟩ :=
    (thm_ader_cond_one_iff_three hK hsym hr hR h_in h_out).mp hdBM
  have hunit_norm {s : ℝ} (hs : 0 < s) {p : E} (hp : p ∈ frontier (s • closedBall (0 : E) 1)) :
      ‖s⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      norm_eq_of_mem_frontier_smul_ball hs hp, inv_mul_cancel₀ hs.ne']
  have hEq_unit (x : E) :
      ∑ i, ((r ^ 2 * lam₀ i) * ⟪x, r⁻¹ • y₀ i⟫_ℝ) • (r⁻¹ • y₀ i) =
        ∑ j, ((R ^ 2 * mu₀ j) * ⟪x, R⁻¹ • z₀ j⟫_ℝ) • (R⁻¹ • z₀ j) := by
    have hL := sum_rankOne_scale y₀ lam₀ (inv_ne_zero hr.ne') x
    have hR' := sum_rankOne_scale z₀ mu₀ (inv_ne_zero hR_pos.ne') x
    simp only [inv_inv] at hL hR'; rw [hL, hR', hEq₀ x]
  obtain ⟨N, M, y', z', lam', mu', hN, hM, hcard, hy', hz', hlam', hmu', hEq'⟩ :=
    reduce_sym_decomp_unit
      (PY := fun u ↦ r • u ∈ frontier K ∩ frontier (r • closedBall (0 : E) 1))
      (PZ := fun u ↦ R • u ∈ frontier K ∩ frontier (R • closedBall (0 : E) 1))
      hN₀ hM₀ (fun i ↦ by simpa [smul_inv_smul₀ hr.ne'] using hy₀ i)
      (fun j ↦ by simpa [smul_inv_smul₀ hR_pos.ne'] using hz₀ j)
      (fun i ↦ hunit_norm hr (hy₀ i).2) (fun j ↦ hunit_norm hR_pos (hz₀ j).2)
      (fun i ↦ mul_pos (sq_pos_of_pos hr) (hlam₀ i))
      (fun j ↦ mul_pos (sq_pos_of_pos hR_pos) (hmu₀ j))
      hEq_unit (by simpa [← Finset.mul_sum] using thm_ader_cond_sum_weights hr hR hy₀ hz₀ hEq₀)
  have hEq_res (x : E) :
      ∑ i, ((r⁻¹ ^ 2 * lam' i) * ⟪x, r • y' i⟫_ℝ) • (r • y' i) =
        ∑ j, ((R⁻¹ ^ 2 * mu' j) * ⟪x, R • z' j⟫_ℝ) • (R • z' j) := by
    rw [sum_rankOne_scale y' lam' hr.ne', sum_rankOne_scale z' mu' hR_pos.ne', hEq' x]
  exact ⟨N, M, fun i ↦ r • y' i, fun j ↦ R • z' j,
    fun i ↦ r⁻¹ ^ 2 * lam' i, fun j ↦ R⁻¹ ^ 2 * mu' j, hN, hM, hcard, hy', hz',
    fun i ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr hr)) (hlam' i),
    fun j ↦ mul_pos (sq_pos_of_pos (inv_pos.mpr hR_pos)) (hmu' j),
    hEq_res, thm_ader_cond_sum_weights hr hR hy' hz' hEq_res⟩

private noncomputable def cube2InnerPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]

private noncomputable def cube2OuterPts : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, -1]]

private lemma cube2_setup :
    (Convex.isConvexBody_symmUnitCube 2).toConvexBody.IsOriginSymmetric ∧
      (1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Convex.symmUnitCube 2 ∧
      Convex.symmUnitCube 2 ⊆ Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (∀ i, cube2InnerPts i ∈ frontier (Convex.symmUnitCube 2) ∩
        frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (∀ j, cube2OuterPts j ∈ frontier (Convex.symmUnitCube 2) ∩
        frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        ∑ i : Fin 2, ((![1, 1] i : ℝ) * ⟪x, cube2InnerPts i⟫_ℝ) • cube2InnerPts i =
          ∑ j : Fin 2, ((![1 / 2, 1 / 2] j : ℝ) * ⟪x, cube2OuterPts j⟫_ℝ) • cube2OuterPts j) := by
  have hR_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hR2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsym : (Convex.isConvexBody_symmUnitCube 2).toConvexBody.IsOriginSymmetric := by
    rw [ConvexBody.isOriginSymmetric_iff]; intro x hx
    refine (Convex.isConvexBody_symmUnitCube 2).mem_toConvexBody_iff.mpr ?_
    rw [← Convex.neg_symmUnitCube 2]
    exact Set.neg_mem_neg.mpr ((Convex.isConvexBody_symmUnitCube 2).mem_toConvexBody_iff.mp hx)
  have h_in : (1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Convex.symmUnitCube 2 := by
    rw [one_smul, Convex.symmUnitCube_def]; intro x hx; rw [mem_closedBall_zero_iff] at hx
    have hsq : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≤ 1 := by
      have h1 := EuclideanSpace.real_norm_sq_eq x; rw [Fin.sum_univ_two] at h1
      nlinarith [norm_nonneg x]
    exact Fin.forall_fin_two.mpr
      ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg (x.ofLp 1)], by nlinarith [sq_nonneg (x.ofLp 1)]⟩,
       abs_le.mpr ⟨by nlinarith [sq_nonneg (x.ofLp 0)], by nlinarith [sq_nonneg (x.ofLp 0)]⟩⟩
  have h_out : Convex.symmUnitCube 2 ⊆
      Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun x hx ↦ by
    have hxb := Convex.symmUnitCube_subset_closedBall 2 hx
    rw [Nat.cast_ofNat, mem_closedBall_zero_iff] at hxb
    refine ⟨(Real.sqrt 2)⁻¹ • x, ?_, smul_inv_smul₀ hR_pos.ne' x⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
    exact (inv_mul_le_one₀ hR_pos).mpr hxb
  have hpt_K (p : EuclideanSpace ℝ (Fin 2)) (h0 : |p.ofLp 0| ≤ 1) (h1 : |p.ofLp 1| ≤ 1) :
      p ∈ Convex.symmUnitCube 2 := by
    rw [Convex.symmUnitCube_def]; exact Fin.forall_fin_two.mpr ⟨h0, h1⟩
  have hy_mem : ∀ i, cube2InnerPts i ∈ frontier (Convex.symmUnitCube 2) ∩
      frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hpt (i : Fin 2) (hK_i : cube2InnerPts i ∈ Convex.symmUnitCube 2)
        (hsq : ‖cube2InnerPts i‖ ^ 2 = 1) (hcoord : (cube2InnerPts i).ofLp i = 1) :
        cube2InnerPts i ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have hnorm : ‖cube2InnerPts i‖ = 1 := by nlinarith [norm_nonneg (cube2InnerPts i)]
      refine ⟨⟨subset_closure hK_i, fun hint ↦ ?_⟩, ?_⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
        let q : EuclideanSpace ℝ (Fin 2) := (1 + δ / 2) • cube2InnerPts i
        have hq : q ∈ Convex.symmUnitCube 2 := interior_subset <| hball <| by
          rw [mem_ball, dist_eq_norm, show q - cube2InnerPts i = (δ / 2) • cube2InnerPts i by
              dsimp [q]; module, norm_smul, Real.norm_of_nonneg (by positivity), hnorm, mul_one]
          exact half_lt_self hδ
        have hqi : |q.ofLp i| ≤ 1 := (Convex.symmUnitCube_def 2 ▸ hq) i
        have hqv : q.ofLp i = 1 + δ / 2 := by
          change (1 + δ / 2) * (cube2InnerPts i).ofLp i = _; rw [hcoord, mul_one]
        rw [hqv, abs_of_pos (by positivity)] at hqi; linarith
      · rw [one_smul, frontier_closedBall 0 one_ne_zero, mem_sphere_zero_iff_norm]; exact hnorm
    have hK0 : cube2InnerPts 0 ∈ Convex.symmUnitCube 2 :=
      hpt_K _ (by simp [cube2InnerPts]) (by simp [cube2InnerPts])
    have hK1 : cube2InnerPts 1 ∈ Convex.symmUnitCube 2 :=
      hpt_K _ (by simp [cube2InnerPts]) (by simp [cube2InnerPts])
    have hn0 : ‖cube2InnerPts 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [cube2InnerPts]
    have hn1 : ‖cube2InnerPts 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [cube2InnerPts]
    exact Fin.forall_fin_two.mpr ⟨hpt 0 hK0 hn0 rfl, hpt 1 hK1 hn1 rfl⟩
  have hz_mem : ∀ j, cube2OuterPts j ∈ frontier (Convex.symmUnitCube 2) ∩
      frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    have hpt (j : Fin 2) (hK_j : cube2OuterPts j ∈ Convex.symmUnitCube 2)
        (hsq : ‖cube2OuterPts j‖ ^ 2 = 2) :
        cube2OuterPts j ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have hnorm : ‖cube2OuterPts j‖ = Real.sqrt 2 := by
        nlinarith [norm_nonneg (cube2OuterPts j), hR_pos, hR2]
      have hfrB : cube2OuterPts j ∈
          frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        have hfr0 : cube2OuterPts j ∈
            frontier ((0 : EuclideanSpace ℝ (Fin 2)) +ᵥ
              (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
          rw [mem_frontier_vadd_smul_iff _ 0 hR_pos, frontier_closedBall 0 one_ne_zero,
            mem_sphere_zero_iff_norm, sub_zero, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hnorm, inv_mul_cancel₀ hR_pos.ne']
        rwa [zero_vadd] at hfr0
      exact ⟨⟨subset_closure hK_j, fun hint ↦ hfrB.2 (interior_mono h_out hint)⟩, hfrB⟩
    have hK0 : cube2OuterPts 0 ∈ Convex.symmUnitCube 2 :=
      hpt_K _ (by simp [cube2OuterPts]) (by simp [cube2OuterPts])
    have hK1 : cube2OuterPts 1 ∈ Convex.symmUnitCube 2 :=
      hpt_K _ (by simp [cube2OuterPts]) (by simp [cube2OuterPts])
    have hn0 : ‖cube2OuterPts 0‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [cube2OuterPts]
    have hn1 : ‖cube2OuterPts 1‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num [cube2OuterPts]
    exact Fin.forall_fin_two.mpr ⟨hpt 0 hK0 hn0, hpt 1 hK1 hn1⟩
  have hEq (x : EuclideanSpace ℝ (Fin 2)) :
      ∑ i : Fin 2, ((![1, 1] i : ℝ) * ⟪x, cube2InnerPts i⟫_ℝ) • cube2InnerPts i =
        ∑ j : Fin 2, ((![1 / 2, 1 / 2] j : ℝ) * ⟪x, cube2OuterPts j⟫_ℝ) • cube2OuterPts j := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    ext k; rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      (simp [cube2InnerPts, cube2OuterPts, PiLp.inner_apply, Fin.sum_univ_two]; ring)
  exact ⟨hsym, h_in, h_out, hy_mem, hz_mem, hEq⟩

/-- Concrete counterexample on the planar unit square `Convex.symmUnitCube 2` (`r = 1`,
`R = Real.sqrt 2`) establishing all standing hypotheses and Banach–Mazur optimality while refuting
both the literal transposed-radii quadratic inequality (via `A = LinearMap.id`) and the weight
identity `1 ^ 2 * ∑ i, lam i = (Real.sqrt 2) ^ 2 * ∑ j, mu j` for positive-weight transposed-radii
decompositions. -/
theorem ader_cond_literal_counterexample :
    (Convex.isConvexBody_symmUnitCube 2).toConvexBody.IsOriginSymmetric ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ Real.sqrt 2 ∧
      (1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ⊆ Convex.symmUnitCube 2 ∧
      Convex.symmUnitCube 2 ⊆ Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      (ConvexBody.banachMazurDist (Convex.isConvexBody_symmUnitCube 2).toConvexBody
        (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)).toReal =
          Real.sqrt 2 / 1 ∧
      ¬ (∀ A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2), A.IsSymmetric →
          ∃ y ∈ frontier (Convex.symmUnitCube 2) ∩
              frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
          ∃ z ∈ frontier (Convex.symmUnitCube 2) ∩
              frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1),
            ⟪(1 : ℝ)⁻¹ • y, A ((1 : ℝ)⁻¹ • y)⟫_ℝ ≤
              ⟪(Real.sqrt 2)⁻¹ • z, A ((Real.sqrt 2)⁻¹ • z)⟫_ℝ) ∧
      (∃ (N M : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin 2))
          (z : Fin M → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N ∧ 0 < M ∧
        (∀ i, y i ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
        (∀ j, z j ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
        (∀ i, 0 < lam i) ∧ (∀ j, 0 < mu j) ∧
        (∀ x, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j)) ∧
      (∀ (N M : ℕ) (y : Fin N → EuclideanSpace ℝ (Fin 2))
          (z : Fin M → EuclideanSpace ℝ (Fin 2)) (lam : Fin N → ℝ) (mu : Fin M → ℝ),
        0 < N → 0 < M →
        (∀ i, y i ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier (Real.sqrt 2 • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
        (∀ j, z j ∈ frontier (Convex.symmUnitCube 2) ∩
          frontier ((1 : ℝ) • closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)) →
        (∀ i, 0 < lam i) → (∀ j, 0 < mu j) →
        (∀ x, ∑ i, (lam i * ⟪x, y i⟫_ℝ) • y i = ∑ j, (mu j * ⟪x, z j⟫_ℝ) • z j) →
        (1 : ℝ) ^ 2 * ∑ i, lam i ≠ Real.sqrt 2 ^ 2 * ∑ j, mu j) := by
  obtain ⟨hsym, h_in, h_out, hy₀_mem, hz₀_mem, hEq₀⟩ := cube2_setup
  have hR_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hrR : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hR2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos1 : ∀ i : Fin 2, 0 < (![1, 1] i : ℝ) := Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hpos2 : ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] j : ℝ) :=
    Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩
  have hdBM : (ConvexBody.banachMazurDist (Convex.isConvexBody_symmUnitCube 2).toConvexBody
      (ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one)).toReal =
        Real.sqrt 2 / 1 :=
    (thm_ader_cond_one_iff_three (Convex.isConvexBody_symmUnitCube 2) hsym one_pos hrR
      h_in h_out).mpr ⟨2, 2, cube2InnerPts, cube2OuterPts, ![1, 1], ![1 / 2, 1 / 2],
        two_pos, two_pos, hy₀_mem, hz₀_mem, hpos1, hpos2, hEq₀⟩
  refine ⟨hsym, one_pos, hrR, h_in, h_out, hdBM, ?_, ?_, ?_⟩
  · intro hlit
    obtain ⟨y, hy, z, hz, hineq⟩ := hlit LinearMap.id (fun _ _ ↦ rfl)
    have hy_n : ‖y‖ = Real.sqrt 2 := norm_eq_of_mem_frontier_smul_ball hR_pos hy.2
    have hz_n : ‖z‖ = 1 := norm_eq_of_mem_frontier_smul_ball one_pos hz.2
    rw [LinearMap.id_apply, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, norm_smul, norm_smul, inv_one, norm_one, one_mul, hy_n, hR2,
      Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hz_n, mul_one, inv_pow, hR2] at hineq
    norm_num at hineq
  · exact ⟨2, 2, cube2OuterPts, cube2InnerPts, ![1 / 2, 1 / 2], ![1, 1],
      two_pos, two_pos, hz₀_mem, hy₀_mem, hpos2, hpos1, fun x ↦ (hEq₀ x).symm⟩
  · intro N M y z lam mu hN _ hy hz hlam _ hEq hbad
    have htr := sum_mul_inner_eq_of_sum_rankOne_eq hEq
    have hy_sq (i : Fin N) : ⟪y i, y i⟫_ℝ = 2 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_frontier_smul_ball hR_pos (hy i).2, hR2]
    have hz_sq (j : Fin M) : ⟪z j, z j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_frontier_smul_ball one_pos (hz j).2, one_pow]
    simp only [hy_sq, hz_sq, mul_one, ← Finset.sum_mul] at htr
    rw [one_pow, one_mul, hR2] at hbad
    have hpos : 0 < ∑ i, lam i :=
      Finset.sum_pos (fun i _ ↦ hlam i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    linarith

end ThmAderCond

end Papers.arxiv_2602_14847
