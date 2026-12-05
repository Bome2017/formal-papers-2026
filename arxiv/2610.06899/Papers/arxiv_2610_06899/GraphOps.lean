module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Guo, Tao Hu, Quanyu Tang, "The
   number of Laplacian eigenvalues of trees less than one", arXiv:2610.06899,
   https://arxiv.org/abs/2610.06899v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Sum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Self-Contained Graph and Laplacian Operations for `arXiv:2610.06899v1`

This module provides self-contained Laplacian spectral utilities and graph operations on canonical
`SimpleGraph` and `Matrix.IsHermitian.eigenvaluesInc` carriers, under standard Lean axioms:

1. **Ascending Laplacian eigenvalues**: `ascLapEigenvalue`, monotonicity, nonnegativity,
   isomorphism invariance, isolated-vertex deletion, unit-shift eigenvalues
   (`eigenvaluesInc_sub_one`), and disjoint-union Laplacian action (`sum_lapMatrix_mulVec_elim`).
2. **Pendant vertices**: `IsPendant` and `isPendant_iff`.
3. **Bridge join**: `bridgeJoin`, symmetry isomorphism `bridgeJoinSymmIso`, tree preservation
   `bridgeJoin_isTree`, and degree formulas.
4. **Pendant attachment**: `attachPendants`, congruence `attachPendantsCongr`, connectivity
   characterization, and edge-count formula.
-/

public section

namespace Papers.arxiv_2610_06899

open SimpleGraph Matrix Finset

/-! ### 1. Ascending Laplacian Eigenvalues -/

/-- The `i`-th ascending Laplacian eigenvalue $\mu_i(G)$ of a finite simple graph `G`, indexed in
nondecreasing order by `Fin (Fintype.card V)`. -/
noncomputable def ascLapEigenvalue {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : ℝ := by
  classical
  exact (G.isHermitian_lapMatrix ℝ).eigenvaluesInc i

/-- `ascLapEigenvalue` agrees with `(G.isHermitian_lapMatrix ℝ).eigenvaluesInc` under any
decidability instances. -/
theorem ascLapEigenvalue_eq_eigenvaluesInc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    ascLapEigenvalue G i = (G.isHermitian_lapMatrix ℝ).eigenvaluesInc i := by
  unfold ascLapEigenvalue
  congr!

/-- Every Laplacian eigenvalue of a finite simple graph is nonnegative. -/
theorem ascLapEigenvalue_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    (i : Fin (Fintype.card V)) : 0 ≤ ascLapEigenvalue G i := by
  classical
  rw [ascLapEigenvalue_eq_eigenvaluesInc]
  exact (G.posSemidef_lapMatrix (R := ℝ)).eigenvaluesInc_nonneg i

/-- The ascending Laplacian eigenvalues of `G` are monotone in the index. -/
theorem ascLapEigenvalue_mono {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Monotone (ascLapEigenvalue G) := by
  classical
  intro i j hij
  rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc]
  exact (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_mono hij

/-- The smallest Laplacian eigenvalue of any nonempty finite simple graph is `0`. -/
theorem ascLapEigenvalue_zero {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ascLapEigenvalue G ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  apply le_antisymm _ (ascLapEigenvalue_nonneg G _)
  rw [ascLapEigenvalue_eq_eigenvaluesInc]
  have h1ne : (1 : V → ℝ) ≠ 0 := by
    intro h
    obtain ⟨v⟩ := ‹Nonempty V›
    have hv := congr_fun h v
    simp at hv
  have hle := (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_zero_le_rayleighQuotient h1ne
  have hray : rayleighQuotient (G.lapMatrix ℝ) (1 : V → ℝ) = 0 := by
    rw [rayleighQuotient_def, G.lapMatrix_mulVec_one_eq_zero ℝ]
    simp
  linarith

/-- Isomorphic finite simple graphs have identical ascending Laplacian eigenvalues. -/
theorem ascLapEigenvalue_reindex {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (i : Fin (Fintype.card W)) :
    ascLapEigenvalue H i =
      ascLapEigenvalue G (Fin.cast (Fintype.card_congr e.toEquiv.symm) i) := by
  classical
  rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc]
  have hmat : H.lapMatrix ℝ = (G.lapMatrix ℝ).reindex e.toEquiv e.toEquiv := by
    ext x y
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
      Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_eq]
    have hadj : H.Adj x y ↔ G.Adj (e.symm x) (e.symm y) :=
      (e.symm.map_rel_iff (a := x) (b := y)).symm
    by_cases hxy : x = y
    · subst hxy
      simp only [Equiv.apply_symm_apply, ↓reduceIte, SimpleGraph.irrefl, sub_zero, Nat.cast_inj]
      convert (e.symm.degree_eq x).symm
      rfl
    · simp only [hxy, Equiv.apply_symm_apply, ↓reduceIte, zero_sub]
      by_cases hH : H.Adj x y
      · have hG : G.Adj (e.symm x) (e.symm y) := hadj.mp hH
        simp only [hH, ↓reduceIte]
        split_ifs with hG'
        · rfl
        · exact absurd hG hG'
      · have hG : ¬ G.Adj (e.symm x) (e.symm y) := mt hadj.mpr hH
        simp only [hH, ↓reduceIte]
        split_ifs with hG'
        · exact absurd hG' hG
        · rfl
  have hcongr :=
    congr_fun (Matrix.IsHermitian.eigenvaluesInc_congr hmat
      (H.isHermitian_lapMatrix ℝ) ((G.isHermitian_lapMatrix ℝ).reindex e.toEquiv)) i
  rw [hcongr, (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_reindex e.toEquiv i]

private lemma dotProduct_lapMatrix_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) :
    x ⬝ᵥ G.lapMatrix ℝ *ᵥ x =
      (∑ u : V, ∑ v : V, if G.Adj u v then (x u - x v) ^ 2 else 0) / 2 := by
  simpa [Matrix.toLinearMap₂'_apply'] using G.lapMatrix_toLinearMap₂' (R := ℝ) x

private lemma dotProduct_self_pos {V : Type*} [Fintype V] {x : V → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hne : ∃ v : V, x v ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨v₀, hv₀⟩ := hne
  have hterm : 0 < x v₀ * x v₀ := mul_self_pos.mpr hv₀
  have hle : x v₀ * x v₀ ≤ ∑ v : V, x v * x v :=
    Finset.single_le_sum (fun v _ ↦ mul_self_nonneg (x v)) (Finset.mem_univ v₀)
  simpa [dotProduct] using lt_of_lt_of_le hterm hle

/-- Adding edges to a finite simple graph cannot decrease any ascending Laplacian eigenvalue. -/
theorem ascLapEigenvalue_mono_of_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hle : G ≤ H) (i : Fin (Fintype.card V)) :
    ascLapEigenvalue G i ≤ ascLapEigenvalue H i := by
  classical
  rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc,
    (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional,
    (H.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional,
    ← minMaxSubspaceFunctional_top, ← minMaxSubspaceFunctional_top]
  refine minMaxSubspaceFunctional_mono (⊤ : Submodule ℝ (V → ℝ)) (by omega)
    (by simp [finrank_top]) ?_
    ((G.isHermitian_lapMatrix ℝ).bddBelow_rayleighQuotient ⊤)
    ((H.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient ⊤)
  intro x _ hx
  rw [rayleighQuotient_def, rayleighQuotient_def]
  refine div_le_div_of_nonneg_right ?_ (le_of_lt (dotProduct_self_pos hx))
  rw [dotProduct_lapMatrix_mulVec_eq, dotProduct_lapMatrix_mulVec_eq]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with hG hH hH
  · exact le_rfl
  · exact (hH (hle hG)).elim
  · exact sq_nonneg _
  · exact le_rfl

/-- Every Laplacian eigenvalue of the empty graph `⊥` is `0`. -/
theorem ascLapEigenvalue_bot {V : Type*} [Fintype V] (i : Fin (Fintype.card V)) :
    ascLapEigenvalue (⊥ : SimpleGraph V) i = 0 := by
  classical
  rw [ascLapEigenvalue_eq_eigenvaluesInc]
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let D : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℝ :=
    Matrix.diagonal fun _ ↦ (0 : ℝ)
  have hD : D.IsHermitian := by
    ext a b
    simp [D, Matrix.conjTranspose_apply]
  have hmat : (⊥ : SimpleGraph V).lapMatrix ℝ = D.reindex e e := by
    ext u v
    simp [SimpleGraph.lapMatrix_bot, D, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hcongr :=
    congr_fun (Matrix.IsHermitian.eigenvaluesInc_congr hmat
      ((⊥ : SimpleGraph V).isHermitian_lapMatrix ℝ) (hD.reindex e)) i
  rw [hcongr, hD.eigenvaluesInc_reindex e i]
  simpa [D] using hD.eigenvaluesInc_diagonal (d := fun _ ↦ (0 : ℝ)) monotone_const
    (Fin.cast (Fintype.card_congr e).symm i)

/-- The smallest Laplacian eigenvalue of $K_2$ is `0`. -/
theorem ascLapEigenvalue_top_fin_two_zero :
    ascLapEigenvalue (⊤ : SimpleGraph (Fin 2)) ⟨0, by decide⟩ = 0 :=
  ascLapEigenvalue_zero (⊤ : SimpleGraph (Fin 2))

/-- The largest Laplacian eigenvalue of $K_2$ is `2`. -/
theorem ascLapEigenvalue_top_fin_two_one :
    ascLapEigenvalue (⊤ : SimpleGraph (Fin 2)) ⟨1, by decide⟩ = 2 := by
  rw [ascLapEigenvalue_eq_eigenvaluesInc]
  let c : ℝ := 1 / Real.sqrt 2
  have hc2 : c * c = 1 / 2 := by
    dsimp only [c]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let U : Matrix (Fin 2) (Fin 2) ℝ := !![c, c; c, -c]
  have hU : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  let d : Fin 2 → ℝ := ![0, 2]
  have hd : Monotone d := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [d] at hab ⊢
  have hD : (Matrix.diagonal d).IsHermitian := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply]
  have hL : (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ = !![(1 : ℝ), -1; -1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl, Finset.card_singleton]
  have hconj : Uᴴ * ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) * U = Matrix.diagonal d := by
    rw [hL]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, d, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith
  have hHerm : ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ).IsHermitian :=
    (⊤ : SimpleGraph (Fin 2)).isHermitian_lapMatrix ℝ
  have h1 := hHerm.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU ⟨1, by decide⟩
  have h2 := congr_fun (Matrix.IsHermitian.eigenvaluesInc_congr hconj
    (Matrix.isHermitian_conjTranspose_mul_mul U hHerm) hD) ⟨1, by decide⟩
  rw [← h1, h2]
  simpa [d] using hD.eigenvaluesInc_diagonal hd ⟨1, by decide⟩

private lemma exists_submodule_finrank_eq {W : Type*} [Fintype W] {k : ℕ}
    (hk : k ≤ Fintype.card W) :
    ∃ F : Submodule ℝ (W → ℝ), Module.finrank ℝ F = k := by
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
    (R := ℝ) (M := W → ℝ) (by simpa [Module.finrank_pi] using hk)
  exact ⟨Submodule.span ℝ (Set.range v), by rw [finrank_span_eq_card hv, Fintype.card_fin]⟩

/-- Erasing an isolated vertex `v` from `G` shifts the nonzero-index Laplacian eigenvalues by at
least one index (in fact, preserves them by removing one zero eigenvalue). -/
theorem ascLapEigenvalue_erase_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (hv : G.degree v = 0)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k < Fintype.card V) :
    ascLapEigenvalue G ⟨k, hk⟩ ≤
      ascLapEigenvalue (G.induce {w : V | w ≠ v})
        ⟨k - 1, by
          have hcard_eq : Fintype.card {w : V | w ≠ v} = Fintype.card {w : V // w ≠ v} :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
          have hcard : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
            simpa [Fintype.card_subtype_compl] using
              Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)
          omega⟩ := by
  classical
  let V' := {w : V | w ≠ v}
  let G' := G.induce V'
  have hcard_eq : Fintype.card V' = Fintype.card {w : V // w ≠ v} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  have hcard : Fintype.card V' + 1 = Fintype.card V := by
    have h1 : Fintype.card {w : V // w ≠ v} + 1 = Fintype.card V := by
      simpa [Fintype.card_subtype_compl] using Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨v⟩)
    omega
  have hk' : k - 1 < Fintype.card V' := by omega
  have hno_adj : ∀ u : V, ¬ G.Adj v u := by
    intro u huv
    have hmem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
    have hpos : 0 < G.degree v := Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  rw [ascLapEigenvalue_eq_eigenvaluesInc, ascLapEigenvalue_eq_eigenvaluesInc,
    (G.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional,
    (G'.isHermitian_lapMatrix ℝ).eigenvaluesInc_eq_minMaxFunctional]
  have hksub : k - 1 + 1 = k := by omega
  rw [hksub, minMaxFunctional_def, minMaxFunctional_def]
  let ι : (V' → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y u ↦ if hu : u = v then 0 else y ⟨u, hu⟩
      map_add' := fun y₁ y₂ ↦ by ext u; by_cases hu : u = v <;> simp [hu]
      map_smul' := fun c y ↦ by ext u; by_cases hu : u = v <;> simp [hu] }
  have hι_inj : Function.Injective ι := by
    intro y₁ y₂ h
    ext ⟨u, hu⟩
    have huv : u ≠ v := hu
    have h1 := congr_fun h u
    simpa [ι, huv] using h1
  have hι_v : ∀ y, ι y v = 0 := fun y ↦ by simp [ι]
  let ev : V → ℝ := Pi.single v 1
  have hev_ne : ev ≠ 0 := by
    intro h
    have := congr_fun h v
    simp [ev] at this
  have hdisj : ∀ F' : Submodule ℝ (V' → ℝ),
      Disjoint (F'.map ι) (Submodule.span ℝ {ev}) := by
    intro F'
    rw [Submodule.disjoint_def]
    intro z hz1 hz2
    rcases Submodule.mem_map.mp hz1 with ⟨y, _, rfl⟩
    rcases Submodule.mem_span_singleton.mp hz2 with ⟨c, hc⟩
    have hcv : c = 0 := by
      have := congr_fun hc v
      simpa [ev, hι_v y] using this
    subst hcv
    simpa using hc.symm
  have hdot_quad : ∀ (y : V' → ℝ) (c : ℝ),
      (ι y + c • ev) ⬝ᵥ G.lapMatrix ℝ *ᵥ (ι y + c • ev) =
        y ⬝ᵥ G'.lapMatrix ℝ *ᵥ y := by
    intro y c
    rw [dotProduct_lapMatrix_mulVec_eq, dotProduct_lapMatrix_mulVec_eq]
    congr 1
    have hinner : ∀ u : V, (∑ w : V,
        if G.Adj u w then ((ι y + c • ev) u - (ι y + c • ev) w) ^ 2 else 0) =
        if hu : u ≠ v then
          ∑ w : V', if G'.Adj ⟨u, hu⟩ w then (y ⟨u, hu⟩ - y w) ^ 2 else 0
        else 0 := by
      intro u
      by_cases hu : u = v
      · subst hu
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte]
        exact Finset.sum_eq_zero fun w _ ↦ by simp [hno_adj w]
      · simp only [ne_eq, hu, not_false_eq_true, ↓reduceDIte]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        have hvt :
            (if G.Adj u v then ((ι y + c • ev) u - (ι y + c • ev) v) ^ 2 else 0) = 0 := by
          have huv : ¬ G.Adj u v := fun h ↦ hno_adj u h.symm
          simp [huv]
        rw [hvt, zero_add,
          Finset.sum_subtype (Finset.univ.erase v) (p := fun w : V ↦ w ∈ V') (by simp [V'])]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hw : w.1 ≠ v := w.2
        simp [G', ι, hu, hw, ev]
    calc ∑ u : V, ∑ w : V,
          if G.Adj u w then ((ι y + c • ev) u - (ι y + c • ev) w) ^ 2 else 0
      _ = ∑ u : V, if hu : u ≠ v then
            ∑ w : V', if G'.Adj ⟨u, hu⟩ w then (y ⟨u, hu⟩ - y w) ^ 2 else 0
          else 0 := Finset.sum_congr rfl fun u _ ↦ hinner u
      _ = ∑ u : V', ∑ w : V', if G'.Adj u w then (y u - y w) ^ 2 else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
          simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
          rw [Finset.sum_subtype (Finset.univ.erase v) (p := fun u : V ↦ u ∈ V') (by simp [V'])]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          have hu : u.1 ≠ v := u.2
          simp [hu]
  have hdot_norm : ∀ (y : V' → ℝ) (c : ℝ),
      (ι y + c • ev) ⬝ᵥ (ι y + c • ev) = y ⬝ᵥ y + c ^ 2 := by
    intro y c
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
    have hvterm : (ι y v + c * ev v) * (ι y v + c * ev v) = c ^ 2 := by
      simp [hι_v y, ev, sq]
    rw [hvterm, add_comm]
    congr 1
    rw [Finset.sum_subtype (Finset.univ.erase v) (p := fun w : V ↦ w ∈ V') (by simp [V'])]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hw : w.1 ≠ v := w.2
    simp [ι, hw, ev]
  have hS'_nonempty : {r : ℝ | ∃ F' : Submodule ℝ (V' → ℝ),
      Module.finrank ℝ F' = k ∧
        subspaceSupNonZero (rayleighQuotient (G'.lapMatrix ℝ)) F' = r}.Nonempty := by
    have hle : k ≤ Fintype.card V' := by omega
    obtain ⟨F', hF'⟩ := exists_submodule_finrank_eq hle
    exact ⟨_, F', hF', rfl⟩
  have hS_bddBelow : BddBelow {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k + 1 ∧
        subspaceSupNonZero (rayleighQuotient (G.lapMatrix ℝ)) F = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨F, hF, rfl⟩
    have hFpos : 0 < Module.finrank ℝ F := by omega
    have hFne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hFpos; omega
    obtain ⟨x, hxF, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
    have hnn : 0 ≤ rayleighQuotient (G.lapMatrix ℝ) x := by
      rw [rayleighQuotient_def]
      exact div_nonneg (by
        rw [dotProduct_lapMatrix_mulVec_eq]
        exact div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
          split_ifs <;> positivity) (by norm_num)) (le_of_lt (dotProduct_self_pos hx0))
    exact le_trans hnn (le_csSup ((G.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F)
      ⟨x, hxF, hx0, rfl⟩)
  refine le_csInf hS'_nonempty ?_
  rintro r ⟨F', hF', rfl⟩
  let F : Submodule ℝ (V → ℝ) := F'.map ι ⊔ Submodule.span ℝ {ev}
  have hFdim : Module.finrank ℝ F = k + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (F'.map ι) (Submodule.span ℝ {ev})
    have hinf : F'.map ι ⊓ Submodule.span ℝ {ev} = ⊥ := (hdisj F').eq_bot
    rw [hinf, finrank_bot, add_zero] at h1
    have hmap : Module.finrank ℝ (F'.map ι) = k := by
      rw [← (Submodule.equivMapOfInjective ι hι_inj F').finrank_eq, hF']
    have hspan : Module.finrank ℝ (Submodule.span ℝ {ev}) = 1 :=
      finrank_span_singleton hev_ne
    dsimp only [F]
    omega
  have hsup_le : subspaceSupNonZero (rayleighQuotient (G.lapMatrix ℝ)) F ≤
      subspaceSupNonZero (rayleighQuotient (G'.lapMatrix ℝ)) F' := by
    have hFne : {t : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient (G.lapMatrix ℝ) x = t}.Nonempty := by
      refine ⟨rayleighQuotient (G.lapMatrix ℝ) ev, ev, ?_, hev_ne, rfl⟩
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton ev))
    have hF'nonneg : 0 ≤ subspaceSupNonZero (rayleighQuotient (G'.lapMatrix ℝ)) F' := by
      have hF'pos : 0 < Module.finrank ℝ F' := by omega
      have hF'ne : F' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF'pos; omega
      obtain ⟨y₀, hy₀F', hy₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hF'ne
      have hnn : 0 ≤ rayleighQuotient (G'.lapMatrix ℝ) y₀ := by
        rw [rayleighQuotient_def]
        exact div_nonneg (by
          rw [dotProduct_lapMatrix_mulVec_eq]
          exact div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
            split_ifs <;> positivity) (by norm_num)) (le_of_lt (dotProduct_self_pos hy₀ne))
      exact le_trans hnn (le_csSup ((G'.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F')
        ⟨y₀, hy₀F', hy₀ne, rfl⟩)
    rw [subspaceSupNonZero_def]
    refine csSup_le hFne ?_
    rintro t ⟨x, hxF, hxne, rfl⟩
    rcases Submodule.mem_sup.mp hxF with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rcases Submodule.mem_map.mp hz₁ with ⟨y, hyF', rfl⟩
    rcases Submodule.mem_span_singleton.mp hz₂ with ⟨c, rfl⟩
    rw [rayleighQuotient_def, hdot_quad, hdot_norm]
    by_cases hy0 : y = 0
    · subst hy0
      simp only [Matrix.mulVec_zero, dotProduct_zero, zero_div]
      exact hF'nonneg
    · have hypos : 0 < y ⬝ᵥ y := dotProduct_self_pos hy0
      have hquad_nn : 0 ≤ y ⬝ᵥ G'.lapMatrix ℝ *ᵥ y := by
        rw [dotProduct_lapMatrix_mulVec_eq]
        exact div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦ by
          split_ifs <;> positivity) (by norm_num)
      have hdiv : (y ⬝ᵥ G'.lapMatrix ℝ *ᵥ y) / (y ⬝ᵥ y + c ^ 2) ≤
          (y ⬝ᵥ G'.lapMatrix ℝ *ᵥ y) / (y ⬝ᵥ y) :=
        div_le_div_of_nonneg_left hquad_nn hypos (by nlinarith)
      rw [← rayleighQuotient_def] at hdiv
      exact le_trans hdiv (le_csSup ((G'.isHermitian_lapMatrix ℝ).bddAbove_rayleighQuotient F')
        ⟨y, hyF', hy0, rfl⟩)
  exact le_trans (csInf_le hS_bddBelow ⟨F, hFdim, rfl⟩) hsup_le

/-- Subtracting the identity matrix shifts every ascending eigenvalue of a real Hermitian matrix
down by `1`. -/
theorem eigenvaluesInc_sub_one {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) (hSub : (A - 1).IsHermitian)
    (k : Fin (Fintype.card V)) :
    hSub.eigenvaluesInc k = hA.eigenvaluesInc k - 1 := by
  rw [hSub.eigenvaluesInc_eq_minMaxFunctional, hA.eigenvaluesInc_eq_minMaxFunctional,
    minMaxFunctional_def, minMaxFunctional_def]
  have hray : ∀ x : V → ℝ, x ≠ 0 → rayleighQuotient (A - 1) x = rayleighQuotient A x - 1 := by
    intro x hx
    have hpos : x ⬝ᵥ x ≠ 0 := ne_of_gt (dotProduct_self_pos hx)
    rw [rayleighQuotient_def, rayleighQuotient_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      dotProduct_sub, sub_div, div_self hpos]
  have hsup : ∀ F : Submodule ℝ (V → ℝ), 1 ≤ Module.finrank ℝ F →
      subspaceSupNonZero (rayleighQuotient (A - 1)) F =
        subspaceSupNonZero (rayleighQuotient A) F - 1 := by
    intro F hF
    have hFne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
    obtain ⟨x₀, hx₀F, hx₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
    have hne1 : {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient (A - 1) x = r}.Nonempty :=
      ⟨_, x₀, hx₀F, hx₀ne, rfl⟩
    have hne2 : {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient A x = r}.Nonempty :=
      ⟨_, x₀, hx₀F, hx₀ne, rfl⟩
    rw [subspaceSupNonZero_def, subspaceSupNonZero_def]
    apply le_antisymm
    · refine csSup_le hne1 ?_
      rintro r ⟨x, hxF, hxne, rfl⟩
      rw [hray x hxne]
      linarith [le_csSup (hA.bddAbove_rayleighQuotient F) ⟨x, hxF, hxne, rfl⟩]
    · have hle : sSup {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient A x = r} ≤
          sSup {r : ℝ | ∃ x ∈ F, x ≠ 0 ∧ rayleighQuotient (A - 1) x = r} + 1 := by
        refine csSup_le hne2 ?_
        rintro r ⟨x, hxF, hxne, rfl⟩
        have h1 := le_csSup (hSub.bddAbove_rayleighQuotient F) ⟨x, hxF, hxne, rfl⟩
        rw [hray x hxne] at h1
        linarith
      linarith
  have hS_ne : {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k.1 + 1 ∧
        subspaceSupNonZero (rayleighQuotient A) F = r}.Nonempty := by
    have hle : k.1 + 1 ≤ Fintype.card V := k.2
    obtain ⟨F, hF⟩ := exists_submodule_finrank_eq hle
    exact ⟨_, F, hF, rfl⟩
  have hSsub_ne : {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k.1 + 1 ∧
        subspaceSupNonZero (rayleighQuotient (A - 1)) F = r}.Nonempty := by
    obtain ⟨_, F, hF, _⟩ := hS_ne
    exact ⟨_, F, hF, rfl⟩
  have hS_bdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k.1 + 1 ∧
        subspaceSupNonZero (rayleighQuotient A) F = r} := by
    obtain ⟨m, hm⟩ := hA.bddBelow_rayleighQuotient ⊤
    refine ⟨m, ?_⟩
    rintro r ⟨F, hF, rfl⟩
    have hFne : F ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hF; omega
    obtain ⟨x, hxF, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hFne
    exact le_trans (hm ⟨x, Submodule.mem_top, hxne, rfl⟩)
      (le_csSup (hA.bddAbove_rayleighQuotient F) ⟨x, hxF, hxne, rfl⟩)
  have hSsub_bdd : BddBelow {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
      Module.finrank ℝ F = k.1 + 1 ∧
        subspaceSupNonZero (rayleighQuotient (A - 1)) F = r} := by
    obtain ⟨m, hm⟩ := hS_bdd
    refine ⟨m - 1, ?_⟩
    rintro r ⟨F, hF, rfl⟩
    rw [hsup F (by omega)]
    have := hm ⟨F, hF, rfl⟩
    linarith
  apply le_antisymm
  · have hle : sInf {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
        Module.finrank ℝ F = k.1 + 1 ∧
          subspaceSupNonZero (rayleighQuotient (A - 1)) F = r} + 1 ≤
        sInf {r : ℝ | ∃ F : Submodule ℝ (V → ℝ),
          Module.finrank ℝ F = k.1 + 1 ∧
            subspaceSupNonZero (rayleighQuotient A) F = r} := by
      refine le_csInf hS_ne ?_
      rintro r ⟨F, hF, rfl⟩
      have h1 := csInf_le hSsub_bdd ⟨F, hF, rfl⟩
      rw [hsup F (by omega)] at h1
      linarith
    linarith
  · refine le_csInf hSsub_ne ?_
    rintro r ⟨F, hF, rfl⟩
    rw [hsup F (by omega)]
    linarith [csInf_le hS_bdd ⟨F, hF, rfl⟩]

/-- The Laplacian matrix of a disjoint union `G₁ ⊕g G₂` acts componentwise on `Sum.elim x₁ x₂`. -/
theorem sum_lapMatrix_mulVec_elim {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G₁ : SimpleGraph V) (G₂ : SimpleGraph W)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (x₁ : V → ℝ) (x₂ : W → ℝ) :
    (G₁ ⊕g G₂).lapMatrix ℝ *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (G₁.lapMatrix ℝ *ᵥ x₁) (G₂.lapMatrix ℝ *ᵥ x₂) := by
  ext z
  cases z with
  | inl u =>
    simp only [SimpleGraph.lapMatrix_mulVec_apply', Sum.elim_inl]
    refine (Finset.sum_bij (fun v _ ↦ Sum.inl v)
      (fun v hv ↦ by simpa using hv)
      (fun v₁ _ v₂ _ h ↦ Sum.inl_injective h)
      (fun y hy ↦ by
        cases y with
        | inl v => exact ⟨v, by simpa using hy, rfl⟩
        | inr w => simp at hy)
      (fun v _ ↦ rfl)).symm
  | inr w =>
    simp only [SimpleGraph.lapMatrix_mulVec_apply', Sum.elim_inr]
    refine (Finset.sum_bij (fun v _ ↦ Sum.inr v)
      (fun v hv ↦ by simpa using hv)
      (fun v₁ _ v₂ _ h ↦ Sum.inr_injective h)
      (fun y hy ↦ by
        cases y with
        | inl v => simp at hy
        | inr v => exact ⟨v, by simpa using hy, rfl⟩)
      (fun v _ ↦ rfl)).symm

/-! ### 2. Pendant Vertices -/

/-- A vertex `v` of a finite simple graph `G` is a *pendant vertex* if it has degree `1`. -/
def IsPendant {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Prop :=
  G.degree v = 1

/-- Definitional characterization of `IsPendant`. -/
@[simp]
theorem isPendant_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    IsPendant G v ↔ G.degree v = 1 :=
  Iff.rfl

/-! ### 3. Bridge Join -/

/-- The *bridge join* `bridgeJoin G H a b` is obtained from the disjoint union `G ⊕g H` by adding
the single bridge edge between `.inl a` and `.inr b`. -/
@[expose] def bridgeJoin {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    SimpleGraph (V ⊕ W) :=
  (G ⊕g H) ⊔ SimpleGraph.fromEdgeSet {s(.inl a, .inr b)}

/-- Definitional unfolding of `bridgeJoin`. -/
theorem bridgeJoin_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    bridgeJoin G H a b = (G ⊕g H) ⊔ SimpleGraph.fromEdgeSet {s(.inl a, .inr b)} :=
  rfl

/-- Adjacency between two left vertices in `bridgeJoin G H a b`. -/
@[simp]
theorem bridgeJoin_adj_inl_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (u v : V) :
    (bridgeJoin G H a b).Adj (.inl u) (.inl v) ↔ G.Adj u v := by
  simp [bridgeJoin]

/-- Adjacency between a left and a right vertex in `bridgeJoin G H a b`. -/
@[simp]
theorem bridgeJoin_adj_inl_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (u : V) (w : W) :
    (bridgeJoin G H a b).Adj (.inl u) (.inr w) ↔ u = a ∧ w = b := by
  simp [bridgeJoin]

/-- Adjacency between a right and a left vertex in `bridgeJoin G H a b`. -/
@[simp]
theorem bridgeJoin_adj_inr_inl {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (w : W) (u : V) :
    (bridgeJoin G H a b).Adj (.inr w) (.inl u) ↔ w = b ∧ u = a := by
  simp [bridgeJoin, and_comm]

/-- Adjacency between two right vertices in `bridgeJoin G H a b`. -/
@[simp]
theorem bridgeJoin_adj_inr_inr {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (a : V) (b : W) (u v : W) :
    (bridgeJoin G H a b).Adj (.inr u) (.inr v) ↔ H.Adj u v := by
  simp [bridgeJoin]

/-- Decidability of adjacency in `bridgeJoin G H a b`. -/
instance instDecidableRelBridgeJoinAdj {V W : Type*} [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (a : V) (b : W) : DecidableRel (bridgeJoin G H a b).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) (bridgeJoin_adj_inl_inl G H a b u v).symm
  | .inl u, .inr w => decidable_of_iff (u = a ∧ w = b) (bridgeJoin_adj_inl_inr G H a b u w).symm
  | .inr w, .inl u => decidable_of_iff (w = b ∧ u = a) (bridgeJoin_adj_inr_inl G H a b w u).symm
  | .inr u, .inr v => decidable_of_iff (H.Adj u v) (bridgeJoin_adj_inr_inr G H a b u v).symm

/-- Symmetry isomorphism `bridgeJoin G H a b ≃g bridgeJoin H G b a`. -/
def bridgeJoinSymmIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (a : V) (b : W) :
    bridgeJoin G H a b ≃g bridgeJoin H G b a where
  toEquiv := Equiv.sumComm V W
  map_rel_iff' := by
    intro x y
    cases x <;> cases y <;> simp

private lemma bridgeJoin_edges_count_mod_two {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {b : W} [DecidableEq V] [DecidableEq W] {x y : V ⊕ W}
    (p : (bridgeJoin G H a b).Walk x y) :
    (p.edges.count s(.inl a, .inr b)) % 2 = if x.isLeft = y.isLeft then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    simp only [Walk.edges_cons, List.count_cons]
    cases u with
    | inl u' =>
      cases v with
      | inl v' =>
        have hne : s((Sum.inl u' : V ⊕ W), Sum.inl v') ≠ s(.inl a, .inr b) := by simp
        simp [hne, ih]
      | inr v' =>
        obtain ⟨hua, hvb⟩ := (bridgeJoin_adj_inl_inr G H a b u' v').mp huv
        have heq : s((Sum.inl u' : V ⊕ W), Sum.inr v') = s(.inl a, .inr b) := by rw [hua, hvb]
        rw [heq]
        simp only [beq_self_eq_true, ↓reduceIte, Sum.isLeft_inl, Sum.isLeft_inr] at ih ⊢
        cases w <;> simp at ih ⊢ <;> omega
    | inr u' =>
      cases v with
      | inl v' =>
        obtain ⟨hub, hva⟩ := (bridgeJoin_adj_inr_inl G H a b u' v').mp huv
        have heq : s((Sum.inr u' : V ⊕ W), Sum.inl v') = s(.inl a, .inr b) := by
          rw [hub, hva, Sym2.eq_swap]
        rw [heq]
        simp only [beq_self_eq_true, ↓reduceIte, Sum.isLeft_inl, Sum.isLeft_inr] at ih ⊢
        cases w <;> simp at ih ⊢ <;> omega
      | inr v' =>
        have hne : s((Sum.inr u' : V ⊕ W), Sum.inr v') ≠ s(.inl a, .inr b) := by simp
        simp [hne, ih]

private lemma exists_liftWalkInl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {b : W} :
    ∀ (n : ℕ) {u v : V} (p : (bridgeJoin G H a b).Walk (.inl u) (.inl v)),
      p.length = n → s(.inl a, .inr b) ∉ p.edges →
      ∃ p' : G.Walk u v,
        p'.map ⟨Sum.inl, fun {x y} h ↦ (bridgeJoin_adj_inl_inl G H a b x y).mpr h⟩ = p
  | 0, _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | 0, _, _, .cons _ _, hlen, _ => by simp at hlen
  | n + 1, u, _, @Walk.cons _ _ _ y _ huy q, hlen, hmem => by
    cases y with
    | inl y' =>
      have huv : G.Adj u y' := (bridgeJoin_adj_inl_inl G H a b u y').mp huy
      have hqlen : q.length = n := by simpa using hlen
      have hqmem : s(.inl a, .inr b) ∉ q.edges := fun h ↦ hmem (List.mem_cons_of_mem _ h)
      obtain ⟨q', hq'⟩ := exists_liftWalkInl n q hqlen hqmem
      exact ⟨Walk.cons huv q', by simp [hq']⟩
    | inr y' =>
      exfalso
      obtain ⟨hua, hvb⟩ := (bridgeJoin_adj_inl_inr G H a b u y').mp huy
      have heq : s((Sum.inl u : V ⊕ W), Sum.inr y') = s(.inl a, .inr b) := by rw [hua, hvb]
      exact hmem (heq ▸ List.mem_cons_self ..)

private lemma exists_liftWalkInr {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {a : V} {b : W} :
    ∀ (n : ℕ) {u v : W} (p : (bridgeJoin G H a b).Walk (.inr u) (.inr v)),
      p.length = n → s(.inl a, .inr b) ∉ p.edges →
      ∃ p' : H.Walk u v,
        p'.map ⟨Sum.inr, fun {x y} h ↦ (bridgeJoin_adj_inr_inr G H a b x y).mpr h⟩ = p
  | 0, _, _, .nil, _, _ => ⟨.nil, rfl⟩
  | 0, _, _, .cons _ _, hlen, _ => by simp at hlen
  | n + 1, u, _, @Walk.cons _ _ _ y _ huy q, hlen, hmem => by
    cases y with
    | inl y' =>
      exfalso
      obtain ⟨hub, hva⟩ := (bridgeJoin_adj_inr_inl G H a b u y').mp huy
      have heq : s((Sum.inr u : V ⊕ W), Sum.inl y') = s(.inl a, .inr b) := by
        rw [hub, hva, Sym2.eq_swap]
      exact hmem (heq ▸ List.mem_cons_self ..)
    | inr y' =>
      have huv : H.Adj u y' := (bridgeJoin_adj_inr_inr G H a b u y').mp huy
      have hqlen : q.length = n := by simpa using hlen
      have hqmem : s(.inl a, .inr b) ∉ q.edges := fun h ↦ hmem (List.mem_cons_of_mem _ h)
      obtain ⟨q', hq'⟩ := exists_liftWalkInr n q hqlen hqmem
      exact ⟨Walk.cons huv q', by simp [hq']⟩

/-- The bridge join of two trees is a tree. -/
theorem bridgeJoin_isTree {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : G.IsTree) (hH : H.IsTree) (a : V) (b : W) :
    (bridgeJoin G H a b).IsTree := by
  classical
  let fL : G →g bridgeJoin G H a b :=
    ⟨Sum.inl, fun {x y} h ↦ (bridgeJoin_adj_inl_inl G H a b x y).mpr h⟩
  let fR : H →g bridgeJoin G H a b :=
    ⟨Sum.inr, fun {x y} h ↦ (bridgeJoin_adj_inr_inr G H a b x y).mpr h⟩
  have hbridge : (bridgeJoin G H a b).Reachable (.inl a) (.inr b) :=
    Adj.reachable ((bridgeJoin_adj_inl_inr G H a b a b).mpr ⟨rfl, rfl⟩)
  have : Nonempty (V ⊕ W) := ⟨.inl a⟩
  refine ⟨⟨?_⟩, ?_⟩
  · intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v => exact (hG.connected u v).map fL
      | inr w => exact ((hG.connected u a).map fL).trans (hbridge.trans ((hH.connected b w).map fR))
    | inr w =>
      cases y with
      | inl u =>
        exact (((hH.connected w b).map fR).trans hbridge.symm).trans ((hG.connected a u).map fL)
      | inr z => exact (hH.connected w z).map fR
  · intro x c hc
    have hcount_mod := bridgeJoin_edges_count_mod_two c
    simp only [↓reduceIte] at hcount_mod
    have hcount_le : c.edges.count s(.inl a, .inr b) ≤ 1 :=
      List.nodup_iff_count_le_one.mp hc.edges_nodup s(.inl a, .inr b)
    have hcount_zero : c.edges.count s(.inl a, .inr b) = 0 := by omega
    have hnotmem : s(.inl a, .inr b) ∉ c.edges := List.count_eq_zero.mp hcount_zero
    cases x with
    | inl u =>
      obtain ⟨c', hmap⟩ := exists_liftWalkInl c.length c rfl hnotmem
      have hc' : c'.IsCycle := by
        rw [← hmap] at hc
        exact hc.of_map
      exact hG.isAcyclic c' hc'
    | inr w =>
      obtain ⟨c', hmap⟩ := exists_liftWalkInr c.length c rfl hnotmem
      have hc' : c'.IsCycle := by
        rw [← hmap] at hc
        exact hc.of_map
      exact hH.isAcyclic c' hc'

/-- Degree of a left vertex in `bridgeJoin G H a b`. -/
theorem degree_bridgeJoin_inl {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) (u : V) :
    (bridgeJoin G H a b).degree (.inl u) = if u = a then G.degree u + 1 else G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hua : u = a
  · subst hua
    have heq : (bridgeJoin G H u b).neighborFinset (.inl u) =
        insert (.inr b) ((G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩) := by
      ext y
      cases y with
      | inl v => simp
      | inr w => simp
    have hnotmem : (Sum.inr b : V ⊕ W) ∉
        (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      simp
    rw [heq, Finset.card_insert_of_notMem hnotmem, Finset.card_map,
      SimpleGraph.card_neighborFinset_eq_degree]
    simp only [↓reduceIte]
  · have heq : (bridgeJoin G H a b).neighborFinset (.inl u) =
        (G.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext y
      cases y with
      | inl v => simp
      | inr w => simp [hua]
    rw [heq, Finset.card_map, SimpleGraph.card_neighborFinset_eq_degree]
    simp only [hua, ↓reduceIte]

/-- Degree of a right vertex in `bridgeJoin G H a b`. -/
theorem degree_bridgeJoin_inr {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (a : V) (b : W) (w : W) :
    (bridgeJoin G H a b).degree (.inr w) = if w = b then H.degree w + 1 else H.degree w := by
  let hiso := bridgeJoinSymmIso G H a b
  have hdeg : (bridgeJoin H G b a).degree (.inl w) = (bridgeJoin G H a b).degree (.inr w) := by
    convert hiso.degree_eq (.inr w)
    rfl
  rw [← hdeg]
  exact degree_bridgeJoin_inl b a w

/-! ### 4. Pendant Attachment -/

/-- `attachPendants B count` attaches `count w` pendant leaves to each vertex `w` of `B`. -/
@[expose] def attachPendants {W : Type*} (B : SimpleGraph W) (count : W → ℕ) :
    SimpleGraph (W ⊕ Σ w : W, Fin (count w)) where
  Adj x y :=
    match x, y with
    | .inl u, .inl v => B.Adj u v
    | .inl u, .inr p => u = p.1
    | .inr p, .inl u => u = p.1
    | .inr _, .inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h.elim⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => exact B.loopless.irrefl u
    | inr _ => exact id⟩

/-- Definitional unfolding of adjacency in `attachPendants B count`. -/
theorem attachPendants_def {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (x y : W ⊕ Σ w : W, Fin (count w)) :
    (attachPendants B count).Adj x y ↔
      match x, y with
      | .inl u, .inl v => B.Adj u v
      | .inl u, .inr p => u = p.1
      | .inr p, .inl u => u = p.1
      | .inr _, .inr _ => False :=
  Iff.rfl

/-- Adjacency between two base vertices in `attachPendants B count`. -/
@[simp]
theorem attachPendants_adj_inl_inl {W : Type*} (B : SimpleGraph W) (count : W → ℕ) (u v : W) :
    (attachPendants B count).Adj (.inl u) (.inl v) ↔ B.Adj u v :=
  Iff.rfl

/-- Adjacency between a base vertex and a pendant leaf in `attachPendants B count`. -/
@[simp]
theorem attachPendants_adj_inl_inr {W : Type*} (B : SimpleGraph W) (count : W → ℕ) (u : W)
    (p : Σ w : W, Fin (count w)) :
    (attachPendants B count).Adj (.inl u) (.inr p) ↔ u = p.1 :=
  Iff.rfl

/-- Adjacency between a pendant leaf and a base vertex in `attachPendants B count`. -/
@[simp]
theorem attachPendants_adj_inr_inl {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (p : Σ w : W, Fin (count w)) (u : W) :
    (attachPendants B count).Adj (.inr p) (.inl u) ↔ u = p.1 :=
  Iff.rfl

/-- No two pendant leaves are adjacent in `attachPendants B count`. -/
@[simp]
theorem attachPendants_adj_inr_inr {W : Type*} (B : SimpleGraph W) (count : W → ℕ)
    (p q : Σ w : W, Fin (count w)) :
    ¬ (attachPendants B count).Adj (.inr p) (.inr q) :=
  id

/-- Decidability of adjacency in `attachPendants B count`. -/
instance instDecidableRelAttachPendantsAdj {W : Type*} [DecidableEq W]
    (B : SimpleGraph W) [DecidableRel B.Adj] (count : W → ℕ) :
    DecidableRel (attachPendants B count).Adj
  | .inl u, .inl v => decidable_of_iff (B.Adj u v) (attachPendants_adj_inl_inl B count u v).symm
  | .inl u, .inr p => decidable_of_iff (u = p.1) (attachPendants_adj_inl_inr B count u p).symm
  | .inr p, .inl u => decidable_of_iff (u = p.1) (attachPendants_adj_inr_inl B count p u).symm
  | .inr _, .inr _ => isFalse id

/-- Congruence of `attachPendants` under a base-graph isomorphism matching multiplicities. -/
def attachPendantsCongr {W₁ W₂ : Type*} {B₁ : SimpleGraph W₁} {B₂ : SimpleGraph W₂}
    {count₁ : W₁ → ℕ} {count₂ : W₂ → ℕ} (e : B₁ ≃g B₂)
    (hc : ∀ w : W₁, count₁ w = count₂ (e w)) :
    attachPendants B₁ count₁ ≃g attachPendants B₂ count₂ where
  toEquiv := Equiv.sumCongr e.toEquiv
    (Equiv.sigmaCongr e.toEquiv fun w ↦ finCongr (hc w))
  map_rel_iff' := by
    intro x y
    cases x with
    | inl u =>
      cases y with
      | inl v => simp [e.map_rel_iff]
      | inr p =>
        change e u = e p.1 ↔ u = p.1
        exact e.injective.eq_iff
    | inr p =>
      cases y with
      | inl v =>
        change e v = e p.1 ↔ v = p.1
        exact e.injective.eq_iff
      | inr q => simp

/-- `attachPendants B count` is connected if and only if the base graph `B` is connected. -/
theorem connected_attachPendants_iff {W : Type*} (B : SimpleGraph W) (count : W → ℕ) :
    (attachPendants B count).Connected ↔ B.Connected := by
  let fB : B →g attachPendants B count :=
    ⟨Sum.inl, fun {u v} h ↦ (attachPendants_adj_inl_inl B count u v).mpr h⟩
  constructor
  · intro hconn
    have : Nonempty W := by
      rcases hconn.nonempty with ⟨x⟩
      cases x with
      | inl w => exact ⟨w⟩
      | inr p => exact ⟨p.1⟩
    refine ⟨?_⟩
    intro u v
    have hreach : (attachPendants B count).Reachable (.inl u) (.inl v) :=
      hconn (.inl u) (.inl v)
    obtain ⟨p⟩ := hreach
    let rec collapse : ∀ {x y : W ⊕ Σ w : W, Fin (count w)},
        (attachPendants B count).Walk x y →
          B.Reachable (Sum.elim id Sigma.fst x) (Sum.elim id Sigma.fst y)
      | _, _, .nil => Reachable.refl _
      | x, _, @Walk.cons _ _ _ z _ hxz q => by
          have hstep : B.Reachable (Sum.elim id Sigma.fst x) (Sum.elim id Sigma.fst z) := by
            cases x with
            | inl u' =>
              cases z with
              | inl z' => exact Adj.reachable hxz
              | inr p =>
                have : u' = p.1 := hxz
                simp [this]
            | inr p =>
              cases z with
              | inl z' =>
                have : z' = p.1 := hxz
                simp [this]
              | inr q' => exact hxz.elim
          exact hstep.trans (collapse q)
    exact collapse p
  · intro hB
    have : Nonempty (W ⊕ Σ w : W, Fin (count w)) := ⟨.inl hB.nonempty.some⟩
    have toBase : ∀ x : W ⊕ Σ w : W, Fin (count w),
        (attachPendants B count).Reachable x (.inl (Sum.elim id Sigma.fst x)) := by
      intro x
      cases x with
      | inl u => exact Reachable.refl _
      | inr p => exact Adj.reachable ((attachPendants_adj_inr_inl B count p p.1).mpr rfl)
    refine ⟨?_⟩
    intro x y
    exact (toBase x).trans
      (((hB (Sum.elim id Sigma.fst x) (Sum.elim id Sigma.fst y)).map fB).trans (toBase y).symm)

/-- The number of edges of `attachPendants B count` equals `B.edgeFinset.card + ∑ w, count w`. -/
theorem card_edgeFinset_attachPendants {W : Type*} [Fintype W] (B : SimpleGraph W)
    [DecidableRel B.Adj] (count : W → ℕ) [DecidableRel (attachPendants B count).Adj] :
    (attachPendants B count).edgeFinset.card = B.edgeFinset.card + ∑ w : W, count w := by
  classical
  let eB : Sym2 W ↪ Sym2 (W ⊕ Σ w : W, Fin (count w)) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let eP : (Σ w : W, Fin (count w)) ↪ Sym2 (W ⊕ Σ w : W, Fin (count w)) :=
    ⟨fun p ↦ s(.inl p.1, .inr p), by
      intro p q h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨_, hpq⟩ | ⟨hfalse, _⟩
      · exact Sum.inr.inj hpq
      · cases hfalse⟩
  have heB : ∀ e', eB e' = Sym2.map Sum.inl e' := fun _ ↦ rfl
  have heP : ∀ p, eP p = s(.inl p.1, .inr p) := fun _ ↦ rfl
  let S₁ := B.edgeFinset.map eB
  let S₂ := (Finset.univ : Finset (Σ w : W, Fin (count w))).map eP
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_map.mp he1 with ⟨e', _, rfl⟩
    rcases Finset.mem_map.mp he2 with ⟨p, _, hp⟩
    induction e' using Sym2.ind with
    | _ u v =>
      rw [heB, heP, Sym2.map_mk, Sym2.eq_iff] at hp
      rcases hp with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  have heq : (attachPendants B count).edgeFinset = S₁ ∪ S₂ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        S₁, S₂, Finset.mem_map, Finset.mem_univ, true_and]
      cases x with
      | inl u =>
        cases y with
        | inl v =>
          constructor
          · intro huv
            exact Or.inl ⟨s(u, v), (attachPendants_adj_inl_inl B count u v).mp huv, rfl⟩
          · rintro (⟨e', he', hmap⟩ | ⟨p, hp⟩)
            · induction e' using Sym2.ind with
              | _ u' v' =>
                rw [heB, Sym2.map_mk, Sym2.eq_iff] at hmap
                simp only [Sum.inl.injEq] at hmap
                rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact he'
                · exact he'.symm
            · rw [heP, Sym2.eq_iff] at hp
              rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> solve | cases h1 | cases h2
        | inr p =>
          constructor
          · intro hup
            have : u = p.1 := (attachPendants_adj_inl_inr B count u p).mp hup
            subst this
            exact Or.inr ⟨p, rfl⟩
          · rintro (⟨e', _, hmap⟩ | ⟨q, hq⟩)
            · induction e' using Sym2.ind with
              | _ u' v' =>
                rw [heB, Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> solve | cases h1 | cases h2
            · rw [heP, Sym2.eq_iff] at hq
              simp only [Sum.inl.injEq, Sum.inr.injEq] at hq
              rcases hq with ⟨rfl, rfl⟩ | ⟨h, _⟩
              · exact rfl
              · cases h
      | inr p =>
        cases y with
        | inl u =>
          constructor
          · intro hup
            have : u = p.1 := (attachPendants_adj_inr_inl B count p u).mp hup
            subst this
            exact Or.inr ⟨p, Sym2.eq_swap⟩
          · rintro (⟨e', _, hmap⟩ | ⟨q, hq⟩)
            · induction e' using Sym2.ind with
              | _ u' v' =>
                rw [heB, Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> solve | cases h1 | cases h2
            · rw [heP, Sym2.eq_iff] at hq
              simp only [Sum.inl.injEq, Sum.inr.injEq] at hq
              rcases hq with ⟨h, _⟩ | ⟨rfl, rfl⟩
              · cases h
              · exact rfl
        | inr q =>
          constructor
          · intro h; exact (attachPendants_adj_inr_inr B count p q h).elim
          · rintro (⟨e', _, hmap⟩ | ⟨r, hr⟩)
            · induction e' using Sym2.ind with
              | _ u' v' =>
                rw [heB, Sym2.map_mk, Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
            · rw [heP, Sym2.eq_iff] at hr
              rcases hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
    Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fin]

end Papers.arxiv_2610_06899
