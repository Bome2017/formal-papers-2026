module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarojini Mohapatra, Hiranmoy Pal,
   "Fractional revival in complementary prisms of graphs", arXiv:2609.12725,
   https://arxiv.org/abs/2609.12725v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_12725.BlockRevival
public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Fractional Revival and Perfect State Transfer in Complementary Prisms

Section 4 (`\label{6s4}`, lines 483–622) of Mohapatra and Pal (*Fractional revival in
complementary prisms of graphs*, `arXiv:2609.12725v1`): fractional revival and PST in
`G.complementaryPrism` relative to `A`, `L`, and `Q` from fixed real states orthogonal to `1`
(Theorems `\label{6t5}`), universal Laplacian PST (`\label{5t4}`, `P_4`),
`C_4 \overline{C_4}` and its two-vertex extension `fig5ExtGraph` (Figure `\label{5fig1}`),
twin pairs, `K_n ∘ K_1`, and complete bipartite complementary
prisms. Theorems `\label{6t5}`, and Corollary `\label{6c3}` hold
for all finite simple graphs `G` without connectedness. Source discrepancies: none.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_12725

/-! ### 1. Spectral Walk Helpers and Graph Isomorphism Transfer -/

section SpectralAndIsoHelpers

theorem matrixWalk_mulVec_eigenvector {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hM : M.IsHermitian) {w : V → ℝ} {θ : ℝ}
    (hw : M *ᵥ w = θ • w) (t : ℝ) :
    matrixWalk M t *ᵥ (Complex.ofReal ∘ w) =
      Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) • (Complex.ofReal ∘ w) := by
  rw [matrixWalk_mulVec_eq_sum_eigenProjection hM t w]
  by_cases hθ : θ ∈ hM.spectrumFinset
  · rw [Finset.sum_eq_single θ]
    · ext x; simp [eigenProjection_of_eigenvector hM hw θ]
    · intro μ _ hne; ext x; simp [eigenProjection_of_eigenvector hM hw μ, hne]
    · exact (absurd hθ ·)
  · have hw0 : w = 0 := by
      have hs := sum_eigenProjection_ofLp hM w
      rw [Finset.sum_eq_zero fun μ hμ ↦ ?_] at hs
      · exact hs.symm
      · have hne : μ ≠ θ := fun heq ↦ hθ (heq ▸ hμ)
        rw [eigenProjection_of_eigenvector hM hw μ, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    rw [hw0]; ext x; simp

private lemma linearIndependent_vertexState_zero_one :
    LinearIndependent ℝ ![vertexState (0 : Fin 2), vertexState 1] :=
  (linearIndependent_pair_iff_ne_pm (isRealPureState_vertexState 0)
    (isRealPureState_vertexState 1)).mpr
    ⟨fun h ↦ by simpa [vertexState_apply] using congrFun h 0,
     fun h ↦ by simpa [vertexState_apply] using congrFun h 0⟩

private lemma isHermitian_twoBlock (a b ζ : ℝ) :
    (!![a, ζ; ζ, b] : Matrix (Fin 2) (Fin 2) ℝ).IsHermitian :=
  (isHermitian_iff_isSymm_real _).mpr (Matrix.ext <| Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨rfl, rfl⟩, Fin.forall_fin_two.mpr ⟨rfl, rfl⟩⟩)

/-- Explicit quantum walk action of `!![a, ζ; ζ, a]` on `vertexState 0`. -/
theorem matrixWalk_twoBlock_apply (a ζ t : ℝ) :
    matrixWalk !![a, ζ; ζ, a] t *ᵥ (Complex.ofReal ∘ vertexState (0 : Fin 2)) =
      Complex.exp (Complex.I * (t : ℂ) * (a : ℂ)) •
        ![Complex.cos ((ζ : ℂ) * (t : ℂ)), Complex.I * Complex.sin ((ζ : ℂ) * (t : ℂ))] := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![a, ζ; ζ, a]
  let s : ℝ := 1 / Real.sqrt 2; let v₁ : Fin 2 → ℝ := ![s, s]; let v₂ : Fin 2 → ℝ := ![s, -s]
  have hH : H.IsHermitian := isHermitian_twoBlock a a ζ
  have hv₁ : H *ᵥ v₁ = (a + ζ) • v₁ := by
    ext i; fin_cases i <;> simp [H, v₁, Matrix.mulVec, dotProduct] <;> ring
  have hv₂ : H *ᵥ v₂ = (a - ζ) • v₂ := by
    ext i; fin_cases i <;> simp [H, v₂, Matrix.mulVec, dotProduct] <;> ring
  have hs2R : s * s = 1 / 2 := by
    dsimp [s]; rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
  have hs2 : (s : ℂ) * (s : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, hs2R]; norm_num
  have he0 : vertexState (0 : Fin 2) = s • v₁ + s • v₂ := by
    ext i; fin_cases i <;> simp [vertexState_apply, v₁, v₂]; linarith [hs2R]
  have he0C : Complex.ofReal ∘ vertexState (0 : Fin 2) =
      (s : ℂ) • (Complex.ofReal ∘ v₁) + (s : ℂ) • (Complex.ofReal ∘ v₂) := by
    ext i; simpa using congrArg Complex.ofReal (congrFun he0 i)
  let E := Complex.exp (Complex.I * (t : ℂ) * (a : ℂ))
  let X := Complex.exp ((ζ : ℂ) * (t : ℂ) * Complex.I)
  let Y := Complex.exp (-((ζ : ℂ) * (t : ℂ)) * Complex.I)
  have hexp1 : Complex.exp (Complex.I * (t : ℂ) * ((a + ζ : ℝ) : ℂ)) = E * X := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (Complex.I * (t : ℂ) * ((a - ζ : ℝ) : ℂ)) = E * Y := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  change matrixWalk H t *ᵥ (Complex.ofReal ∘ vertexState (0 : Fin 2)) = _
  rw [he0C, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    matrixWalk_mulVec_eigenvector hH hv₁ t, matrixWalk_mulVec_eigenvector hH hv₂ t]
  refine funext <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, v₁, v₂,
      Matrix.cons_val_zero, Complex.cos]
    rw [hexp1, hexp2, show (s : ℂ) * (E * X * ↑s) + (s : ℂ) * (E * Y * ↑s) =
      E * ((s : ℂ) * (s : ℂ)) * (X + Y) by ring, hs2]; ring
  · simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, v₁, v₂,
      Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_neg, Complex.sin]
    rw [hexp1, hexp2, show (s : ℂ) * (E * X * ↑s) + (s : ℂ) * (E * Y * -↑s) =
      E * ((s : ℂ) * (s : ℂ)) * (X - Y) by ring, hs2]
    linear_combination -((Y - X) / 2 * E) * Complex.I_sq

private lemma twoBlock_hasFractionalRevival (a b ζ : ℝ) (hζ : ζ ^ 2 = 1) :
    HasFractionalRevival !![a, ζ; ζ, b] (vertexState 0) (vertexState 1) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![a, ζ; ζ, b]
  let m : ℝ := (a + b) / 2; let Δ : ℝ := (a - b) / 2; let r : ℝ := Real.sqrt (Δ ^ 2 + ζ ^ 2)
  have hr2 : r ^ 2 = Δ ^ 2 + 1 := by dsimp [r]; rw [Real.sq_sqrt (by positivity), hζ]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by rw [hζ]; positivity)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  let v₁ : Fin 2 → ℝ := ![ζ, r - Δ]; let v₂ : Fin 2 → ℝ := ![ζ, -r - Δ]
  have hH : H.IsHermitian := isHermitian_twoBlock a b ζ
  have hv₁ : H *ᵥ v₁ = (m + r) • v₁ := by
    ext i; fin_cases i <;> simp only [H, v₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, m, Δ] <;>
      first | (dsimp [m, Δ] at hr2; linear_combination -hr2 + hζ) | ring
  have hv₂ : H *ᵥ v₂ = (m - r) • v₂ := by
    ext i; fin_cases i <;> simp only [H, v₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, m, Δ] <;>
      first | (dsimp [m, Δ] at hr2; linear_combination -hr2 + hζ) | ring
  let c₁ : ℝ := ζ * (r + Δ) / (2 * r); let c₂ : ℝ := ζ * (r - Δ) / (2 * r)
  have h2r : 2 * r ≠ 0 := by linarith
  have he0 : vertexState (0 : Fin 2) = c₁ • v₁ + c₂ • v₂ := by
    ext i; fin_cases i <;> simp [vertexState_apply, v₁, v₂, c₁, c₂] <;> field_simp [h2r] <;>
      first | (rw [hζ]; ring) | ring
  have he0C : Complex.ofReal ∘ vertexState (0 : Fin 2) =
      (c₁ : ℂ) • (Complex.ofReal ∘ v₁) + (c₂ : ℂ) • (Complex.ofReal ∘ v₂) := by
    ext i; simpa using congrArg Complex.ofReal (congrFun he0 i)
  let τ : ℝ := Real.pi / (2 * r)
  let w := matrixWalk H τ *ᵥ (Complex.ofReal ∘ vertexState (0 : Fin 2))
  have hw_eq : w = (w 0) • (Complex.ofReal ∘ vertexState 0) +
      (w 1) • (Complex.ofReal ∘ vertexState 1) := by
    ext i; fin_cases i <;> simp [vertexState_apply]
  have hw1_ne : w 1 ≠ 0 := by
    let E := Complex.exp (Complex.I * (τ : ℂ) * (m : ℂ))
    have hrt : (τ : ℂ) * (r : ℂ) = (Real.pi : ℂ) / 2 := by
      dsimp [τ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr_pos.ne']
    have hsub : w 1 = (c₁ : ℂ) * (Complex.exp (Complex.I * ↑τ * ↑(m + r)) * ↑(r - Δ)) +
        (c₂ : ℂ) * (Complex.exp (Complex.I * ↑τ * ↑(m - r)) * ↑(-r - Δ)) := by
      simp [w, he0C, Matrix.mulVec_add, Matrix.mulVec_smul,
        matrixWalk_mulVec_eigenvector hH hv₁ τ, matrixWalk_mulVec_eigenvector hH hv₂ τ, v₁, v₂]
    have hc_diff : c₁ * (r - Δ) - c₂ * (-r - Δ) = ζ / r := by
      rw [show c₁ * (r - Δ) - c₂ * (-r - Δ) = ζ * (2 * (r ^ 2 - Δ ^ 2)) / (2 * r) by
          dsimp [c₁, c₂]; ring, hr2]
      field_simp [hr_pos.ne']; ring
    rw [show Complex.I * ↑τ * ↑(m + r) = Complex.I * ↑τ * ↑m + ↑Real.pi / 2 * Complex.I by
        push_cast; linear_combination Complex.I * hrt,
      show Complex.I * ↑τ * ↑(m - r) = Complex.I * ↑τ * ↑m + -↑Real.pi / 2 * Complex.I by
        push_cast; linear_combination -Complex.I * hrt, Complex.exp_add, Complex.exp_add,
      Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I] at hsub
    rw [hsub, show (c₁ : ℂ) * (E * Complex.I * ↑(r - Δ)) +
        (c₂ : ℂ) * (E * -Complex.I * ↑(-r - Δ)) =
        ((c₁ * (r - Δ) - c₂ * (-r - Δ) : ℝ) : ℂ) * E * Complex.I by push_cast; ring, hc_diff]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hζ_ne hr_pos.ne'))
      (Complex.exp_ne_zero _)) Complex.I_ne_zero
  exact (hasFractionalRevival_def _ _ _).mpr ⟨τ, (hasFractionalRevivalAt_def _ _ _ τ).mpr
    ⟨isRealPureState_vertexState 0, isRealPureState_vertexState 1,
      linearIndependent_vertexState_zero_one, by dsimp [τ]; positivity, w 0, w 1, hw1_ne, hw_eq⟩⟩

theorem HasRealPSTAt.symm {V : Type*} [Fintype V] [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {u v : V → ℝ} {τ : ℝ} (h : HasRealPSTAt M u v τ) :
    HasRealPSTAt M v u τ := by
  obtain ⟨hu, hv, hli, hτ, γ, hγ, hwalk⟩ := (hasRealPSTAt_def M u v τ).mp h
  have hSymm := (isHermitian_iff_isSymm_real M).mp hM
  have hne := (linearIndependent_pair_iff_ne_pm hu hv).mp hli
  have hli' : LinearIndependent ℝ ![v, u] := (linearIndependent_pair_iff_ne_pm hv hu).mpr
    ⟨hne.1.symm, fun heq ↦ hne.2 (by rw [heq, neg_neg])⟩
  have hwalk_v : matrixWalk M τ *ᵥ (Complex.ofReal ∘ v) = γ • (Complex.ofReal ∘ u) := by
    have hconj := congrArg star hwalk
    have hL : star (matrixWalk M τ *ᵥ (Complex.ofReal ∘ u)) =
        matrixWalk M (-τ) *ᵥ (Complex.ofReal ∘ u) := by
      ext i; simp only [Pi.star_apply, Matrix.mulVec, dotProduct, Function.comp_apply, star_sum,
        star_mul', Complex.star_def, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h1 := congrArg (fun A : Matrix V V ℂ ↦ A j i) (matrixWalk_conjTranspose hSymm τ)
      have h2 := congrArg (fun A : Matrix V V ℂ ↦ A i j) (matrixWalk_transpose hSymm (-τ))
      rw [show starRingEnd ℂ (matrixWalk M τ i j) = matrixWalk M (-τ) i j by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using h1.trans h2, mul_comm]
    rw [hL, show star (γ • (Complex.ofReal ∘ v)) = star γ • (Complex.ofReal ∘ v) by
      ext i; simp [mul_comm]] at hconj
    have hmul := congrArg (matrixWalk M τ *ᵥ ·) hconj
    rw [Matrix.mulVec_mulVec, ← matrixWalk_add, add_neg_cancel, matrixWalk_zero,
      Matrix.one_mulVec, Matrix.mulVec_smul] at hmul
    have hγs : γ * star γ = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hγ]; norm_num
    have hinv := congrArg (γ • ·) hmul
    rw [smul_smul, hγs, one_smul] at hinv; exact hinv.symm
  exact (hasRealPSTAt_def M v u τ).mpr ⟨hv, hu, hli', hτ, γ, hγ, hwalk_v⟩

private lemma isRealPureState_comp_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u : V → ℝ) :
    IsRealPureState (u ∘ e.symm) ↔ IsRealPureState u := by
  simp only [isRealPureState_def, dotProduct, Function.comp_apply]
  rw [Fintype.sum_equiv e.toEquiv.symm
    (fun w ↦ u (e.symm w) * u (e.symm w)) (fun v ↦ u v * u v) fun _ ↦ rfl]

private lemma linearIndependent_comp_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V → ℝ) :
    LinearIndependent ℝ ![u ∘ e.symm, v ∘ e.symm] ↔ LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  exact ⟨fun h c hc i ↦ h c (funext fun w ↦ by simpa [Fin.sum_univ_two] using congrFun hc _) i,
    fun h c hc i ↦ h c (funext fun a ↦ by simpa [Fin.sum_univ_two] using congrFun hc (e a)) i⟩

theorem iso_hasFractionalRevivalAt_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (kind : GraphMatrixKind)
    (u v : V → ℝ) (τ : ℝ) :
    HasFractionalRevivalAt (graphMatrix G kind) u v τ ↔
      HasFractionalRevivalAt (graphMatrix H kind) (u ∘ e.symm) (v ∘ e.symm) τ := by
  rw [hasFractionalRevivalAt_def, hasFractionalRevivalAt_def, isRealPureState_comp_iso e u,
    isRealPureState_comp_iso e v, linearIndependent_comp_iso e u v, iso_matrixWalk_mulVec e kind]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    exists_congr fun α ↦ exists_congr fun β ↦ and_congr Iff.rfl ?_
  rw [funext_iff, funext_iff]; exact Equiv.forall_congr_left e.toEquiv

theorem iso_hasFractionalRevival_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (kind : GraphMatrixKind)
    (u v : V → ℝ) :
    HasFractionalRevival (graphMatrix G kind) u v ↔
      HasFractionalRevival (graphMatrix H kind) (u ∘ e.symm) (v ∘ e.symm) := by
  simp only [hasFractionalRevival_def, iso_hasFractionalRevivalAt_iff e kind u v]

theorem iso_hasRealPSTAt_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (kind : GraphMatrixKind)
    (u v : V → ℝ) (τ : ℝ) :
    HasRealPSTAt (graphMatrix G kind) u v τ ↔
      HasRealPSTAt (graphMatrix H kind) (u ∘ e.symm) (v ∘ e.symm) τ := by
  rw [hasRealPSTAt_def, hasRealPSTAt_def, isRealPureState_comp_iso e u,
    isRealPureState_comp_iso e v, linearIndependent_comp_iso e u v, iso_matrixWalk_mulVec e kind]
  refine and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <| and_congr Iff.rfl <|
    exists_congr fun γ ↦ and_congr Iff.rfl ?_
  rw [funext_iff, funext_iff]; exact Equiv.forall_congr_left e.toEquiv

theorem iso_hasRealPST_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (kind : GraphMatrixKind)
    (u v : V → ℝ) :
    HasRealPST (graphMatrix G kind) u v ↔
      HasRealPST (graphMatrix H kind) (u ∘ e.symm) (v ∘ e.symm) := by
  simp only [hasRealPST_def, iso_hasRealPSTAt_iff e kind u v]

end SpectralAndIsoHelpers

/-! ### 2. Revival and PST from Fixed States Orthogonal to `1` -/

section ComplementaryPrismFixedState

private def prismDiagShift : GraphMatrixKind → ℝ | .adj => 0 | .lap => 1 | .signless => 1
private def prismOffDiagSign : GraphMatrixKind → ℝ | .adj => 1 | .lap => -1 | .signless => 1

private lemma prismOffDiagSign_sq (kind : GraphMatrixKind) : prismOffDiagSign kind ^ 2 = 1 := by
  cases kind <;> norm_num [prismOffDiagSign]

private lemma graphMatrix_complementaryPrism_eq_fromBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) :
    graphMatrix G.complementaryPrism kind =
      Matrix.fromBlocks (graphMatrix G kind + prismDiagShift kind • (1 : Matrix V V ℝ))
        (prismOffDiagSign kind • (1 : Matrix V V ℝ))
        (prismOffDiagSign kind • (1 : Matrix V V ℝ))
        (graphMatrix Gᶜ kind + prismDiagShift kind • (1 : Matrix V V ℝ)) := by
  cases kind <;> simp [graphMatrix_adj, graphMatrix_lap, graphMatrix_signless,
    G.adjMatrix_complementaryPrism (R := ℝ), G.lapMatrix_complementaryPrism (R := ℝ),
    G.signlessLapMatrix_complementaryPrism (R := ℝ), prismDiagShift, prismOffDiagSign]

private lemma exists_compl_eigenvector_of_dotProduct_ones_eq_zero {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind)
    {u : V → ℝ} {θ : ℝ} (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) (hu : graphMatrix G kind *ᵥ u = θ • u) :
    ∃ μ : ℝ, graphMatrix Gᶜ kind *ᵥ u = μ • u := by
  cases kind
  · rw [graphMatrix_adj] at hu ⊢
    exact ⟨-1 - θ, G.adjMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu⟩
  · rw [graphMatrix_lap] at hu ⊢
    exact ⟨(Fintype.card V : ℝ) - θ, G.lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu⟩
  · rw [graphMatrix_signless] at hu ⊢
    exact ⟨(Fintype.card V : ℝ) - 2 - θ,
      G.signlessLapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero hu1 hu⟩

private noncomputable def prismLiftMatrix {V : Type*} (u : V → ℝ) : Matrix (V ⊕ V) (Fin 2) ℝ :=
  fun p j ↦ if j = 0 then Sum.elim u (0 : V → ℝ) p else Sum.elim (0 : V → ℝ) u p

private lemma prismLiftMatrix_mulVec_zero {V : Type*} (u : V → ℝ) :
    prismLiftMatrix u *ᵥ vertexState (0 : Fin 2) = Sum.elim u (0 : V → ℝ) := by
  ext (v | v) <;> simp [prismLiftMatrix, Matrix.mulVec, dotProduct, vertexState_apply]

private lemma prismLiftMatrix_mulVec_one {V : Type*} (u : V → ℝ) :
    prismLiftMatrix u *ᵥ vertexState (1 : Fin 2) = Sum.elim (0 : V → ℝ) u := by
  ext (v | v) <;> simp [prismLiftMatrix, Matrix.mulVec, dotProduct, vertexState_apply]

private lemma prismLiftMatrix_transpose_mul {V : Type*} [Fintype V] {u : V → ℝ}
    (hu : IsRealPureState u) : (prismLiftMatrix u)ᵀ * prismLiftMatrix u = 1 := by
  have hd : u ⬝ᵥ u = 1 := (isRealPureState_def u).mp hu
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [prismLiftMatrix, Matrix.mul_apply, Fintype.sum_sum_type] <;>
    simpa [dotProduct] using hd

private lemma fromBlocks_mulVec_sumElim {V : Type*} [Fintype V] [DecidableEq V]
    (M₁ M₂ : Matrix V V ℝ) (ζ : ℝ) (u v : V → ℝ) :
    Matrix.fromBlocks M₁ (ζ • (1 : Matrix V V ℝ)) (ζ • (1 : Matrix V V ℝ)) M₂ *ᵥ Sum.elim u v =
      Sum.elim (M₁ *ᵥ u + ζ • v) (ζ • u + M₂ *ᵥ v) := by
  ext (x | x) <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.one_apply, mul_ite]

private lemma graphMatrix_complementaryPrism_intertwine {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {u : V → ℝ} {θ μ : ℝ}
    (hG : graphMatrix G kind *ᵥ u = θ • u) (hGc : graphMatrix Gᶜ kind *ᵥ u = μ • u) :
    graphMatrix G.complementaryPrism kind * prismLiftMatrix u =
      prismLiftMatrix u * !![θ + prismDiagShift kind, prismOffDiagSign kind;
        prismOffDiagSign kind, μ + prismDiagShift kind] := by
  rw [graphMatrix_complementaryPrism_eq_fromBlocks]
  refine Matrix.ext fun p ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · change (Matrix.fromBlocks _ _ _ _ *ᵥ fun q ↦ prismLiftMatrix u q 0) p = _
    rw [show (fun q ↦ prismLiftMatrix u q 0) = Sum.elim u (0 : V → ℝ) by
        ext q; simp [prismLiftMatrix], fromBlocks_mulVec_sumElim]
    simp_rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hG]
    rcases p with v | v <;> simp [prismLiftMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · change (Matrix.fromBlocks _ _ _ _ *ᵥ fun q ↦ prismLiftMatrix u q 1) p = _
    rw [show (fun q ↦ prismLiftMatrix u q 1) = Sum.elim (0 : V → ℝ) u by
        ext q; simp [prismLiftMatrix], fromBlocks_mulVec_sumElim]
    simp_rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hGc]
    rcases p with v | v <;> simp [prismLiftMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- **Theorem `\label{6t5}` (Walk invariance for fixed states orthogonal to `1`)**:
for any fixed state `u` of `M(G)` (`M ∈ {A, L, Q}`) satisfying `u ⬝ᵥ 1 = 0`,
`U_{M(G G̅)}(t) [u, 0]^T` remains in `span {[u, 0]^T, [0, u]^T}` for all `t : ℝ`. -/
theorem complementaryPrism_fixedState_revival {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {u : V → ℝ}
    (hfix : IsFixedRealState (graphMatrix G kind) u) (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) :
    ∀ t : ℝ, ∃ α β : ℂ,
      matrixWalk (graphMatrix G.complementaryPrism kind) t *ᵥ (Complex.ofReal ∘ Sum.elim u 0) =
        α • (Complex.ofReal ∘ Sum.elim u 0) + β • (Complex.ofReal ∘ Sum.elim 0 u) := by
  obtain ⟨_, θ, hG⟩ :=
    (isFixedRealState_iff_eigenvector (graphMatrix_isHermitian G kind) u).mp hfix
  obtain ⟨μ, hGc⟩ := exists_compl_eigenvector_of_dotProduct_ones_eq_zero G kind hu1 hG
  have hMQ := graphMatrix_complementaryPrism_intertwine G kind hG hGc
  intro t
  let w := matrixWalk !![θ + prismDiagShift kind, prismOffDiagSign kind;
      prismOffDiagSign kind, μ + prismDiagShift kind] t *ᵥ
    (Complex.ofReal ∘ vertexState (0 : Fin 2))
  refine ⟨w 0, w 1, ?_⟩
  have hw : w = (w 0) • (Complex.ofReal ∘ vertexState 0) +
      (w 1) • (Complex.ofReal ∘ vertexState 1) := by
    ext i; fin_cases i <;> simp [vertexState_apply]
  have hmap (z : Fin 2 → ℝ) : Complex.ofReal ∘ (prismLiftMatrix u *ᵥ z) =
      (prismLiftMatrix u).map Complex.ofRealHom *ᵥ (Complex.ofReal ∘ z) := by
    ext i; simp [Matrix.mulVec, dotProduct]
  rw [show Sum.elim u (0 : V → ℝ) = prismLiftMatrix u *ᵥ vertexState (0 : Fin 2) from
      (prismLiftMatrix_mulVec_zero u).symm, intertwine_matrixWalk_mulVec hMQ t (vertexState 0)]
  change (prismLiftMatrix u).map Complex.ofRealHom *ᵥ w = _
  conv_lhs => rw [hw]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, ← hmap, ← hmap,
    prismLiftMatrix_mulVec_zero, prismLiftMatrix_mulVec_one]

/-- **Theorem `\label{6t5}` (Fractional revival for pure fixed states orthogonal to `1`)**:
for any real pure fixed state `u` of `M(G)` (`M ∈ {A, L, Q}`) satisfying `u ⬝ᵥ 1 = 0`,
`G.complementaryPrism` exhibits fractional revival from `[u, 0]^T` to `[0, u]^T`. -/
theorem complementaryPrism_hasFractionalRevival_of_fixedState {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind)
    {u : V → ℝ} (hu : IsRealPureState u) (hfix : IsFixedRealState (graphMatrix G kind) u)
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) :
    HasFractionalRevival (graphMatrix G.complementaryPrism kind)
      (Sum.elim u 0) (Sum.elim 0 u) := by
  obtain ⟨_, θ, hG⟩ :=
    (isFixedRealState_iff_eigenvector (graphMatrix_isHermitian G kind) u).mp hfix
  obtain ⟨μ, hGc⟩ := exists_compl_eigenvector_of_dotProduct_ones_eq_zero G kind hu1 hG
  have hMQ := graphMatrix_complementaryPrism_intertwine G kind hG hGc
  rw [← prismLiftMatrix_mulVec_zero u, ← prismLiftMatrix_mulVec_one u,
    ← intertwine_hasFractionalRevival_iff hMQ (prismLiftMatrix_transpose_mul hu)]
  exact twoBlock_hasFractionalRevival (θ + prismDiagShift kind) (μ + prismDiagShift kind)
    (prismOffDiagSign kind) (prismOffDiagSign_sq kind)

private lemma twoBlock_hasRealPSTAt_of_eq (a ζ : ℝ) (hζ : ζ = 1 ∨ ζ = -1) (t : ℝ) :
    HasRealPSTAt !![a, ζ; ζ, a] (vertexState 0) (vertexState 1) t ↔
      0 < t ∧ ∃ k : ℤ, t = ((2 * (k : ℝ) + 1) * Real.pi) / 2 := by
  rw [hasRealPSTAt_def]
  constructor
  · rintro ⟨_, _, _, ht, γ, _, hwalk⟩
    rw [matrixWalk_twoBlock_apply] at hwalk
    have h0 := congrFun hwalk 0
    simp only [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, Function.comp_apply,
      vertexState_apply, zero_ne_one, ↓reduceIte, Complex.ofReal_zero, mul_zero] at h0
    have hcosC : Complex.cos ((ζ : ℂ) * (t : ℂ)) = 0 :=
      (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
    have hcosR : Real.cos (ζ * t) = 0 := Complex.ofReal_inj.mp (by
      rw [Complex.ofReal_cos, Complex.ofReal_zero]; simpa [Complex.ofReal_mul] using hcosC)
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (by rcases hζ with rfl | rfl <;> simpa using hcosR)
    exact ⟨ht, k, hk⟩
  · rintro ⟨ht, k, htk⟩
    let τ : ℝ := ((2 * (k : ℝ) + 1) * Real.pi) / 2
    have hcos_z : Real.cos (ζ * τ) = 0 := by
      rcases hζ with rfl | rfl <;> simpa [τ] using Real.cos_eq_zero_iff.mpr ⟨k, rfl⟩
    have hsin_n : ‖Complex.sin ((ζ : ℂ) * (τ : ℂ))‖ = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
      exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
        (by rw [sq_abs, one_pow]; nlinarith [Real.sin_sq_add_cos_sq (ζ * τ), hcos_z])
    have hexp_n : ‖Complex.exp (Complex.I * (τ : ℂ) * (a : ℂ))‖ = 1 := by
      rw [show Complex.I * (τ : ℂ) * (a : ℂ) = ((τ * a : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hcosC : Complex.cos ((ζ : ℂ) * (τ : ℂ)) = 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_cos]; simp [hcos_z]
    have hwalk : matrixWalk !![a, ζ; ζ, a] τ *ᵥ (Complex.ofReal ∘ vertexState (0 : Fin 2)) =
        (Complex.exp (Complex.I * (τ : ℂ) * (a : ℂ)) * Complex.I *
          Complex.sin ((ζ : ℂ) * (τ : ℂ))) • (Complex.ofReal ∘ vertexState 1) := by
      rw [matrixWalk_twoBlock_apply]
      ext i; fin_cases i <;> simp [vertexState_apply, hcosC]; ring
    rw [htk]
    exact ⟨isRealPureState_vertexState 0, isRealPureState_vertexState 1,
      linearIndependent_vertexState_zero_one, htk.symm ▸ ht, _,
      by rw [norm_mul, norm_mul, hexp_n, Complex.norm_I, hsin_n, one_mul, one_mul], hwalk⟩

/-- **Theorem `\label{6t7}` (Time characterization of PST from a fixed state)**:
under the premise of Theorem `\label{6t5}` with eigenvalues `θ` of `M(G)` and `μ` of `M(Gᶜ)`,
`G.complementaryPrism` exhibits PST between `[u, 0]^T` and `[0, u]^T` at time `t` iff
`θ = μ`, `0 < t`, and `t` is an odd integer multiple of `π / 2`. -/
theorem complementaryPrism_hasRealPSTAt_iff_of_fixedState {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind)
    {u : V → ℝ} (hu : IsRealPureState u) (hfix : IsFixedRealState (graphMatrix G kind) u)
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) {θ μ : ℝ} (hG : graphMatrix G kind *ᵥ u = θ • u)
    (hGc : graphMatrix Gᶜ kind *ᵥ u = μ • u) (t : ℝ) :
    HasRealPSTAt (graphMatrix G.complementaryPrism kind) (Sum.elim u 0) (Sum.elim 0 u) t ↔
      θ = μ ∧ 0 < t ∧ ∃ k : ℤ, t = ((2 * (k : ℝ) + 1) * Real.pi) / 2 := by
  have hu_ne : u ≠ 0 :=
    ((isFixedRealState_iff_eigenvector (graphMatrix_isHermitian G kind) u).mp hfix).1
  obtain ⟨μ', hGc'⟩ := exists_compl_eigenvector_of_dotProduct_ones_eq_zero G kind hu1 hG
  have hμ' : μ' = μ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu_ne
    exact mul_right_cancel₀ hi (congrFun (hGc'.symm.trans hGc) i)
  subst hμ'
  have hMQ := graphMatrix_complementaryPrism_intertwine G kind hG hGc'
  rw [← prismLiftMatrix_mulVec_zero u, ← prismLiftMatrix_mulVec_one u,
    ← intertwine_hasRealPSTAt_iff hMQ (prismLiftMatrix_transpose_mul hu) t]
  let δ := prismDiagShift kind; let ζ := prismOffDiagSign kind
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![θ + δ, ζ; ζ, μ' + δ]
  have hζ : ζ = 1 ∨ ζ = -1 := by cases kind <;> simp [ζ, prismOffDiagSign]
  constructor
  · intro hpst_at
    have hH : H.IsHermitian := isHermitian_twoBlock (θ + δ) (μ' + δ) ζ
    have hsc := ((hasRealPST_def _ _ _).mpr ⟨t, hpst_at⟩).areStronglyCospectralReal hH
    obtain ⟨θ₀, hθ₀⟩ :=
      activeEigenvalues_nonempty_of_ne_zero hH (isRealPureState_vertexState 0).ne_zero
    have hproj := ((areStronglyCospectralReal_def hH _ _).mp hsc).2.2.2 θ₀ hθ₀
    let v : Fin 2 → ℝ := ⇑(hH.eigenProjection θ₀ (WithLp.toLp 2 (vertexState 0)))
    have hv_ne : v ≠ 0 := fun h0 ↦
      ((hH.mem_activeEigenvalues_iff _ _).mp hθ₀) (WithLp.ofLp_injective 2 (funext (congrFun h0)))
    have hv_eig : H *ᵥ v = θ₀ • v := eigenProjection_mulVec hH θ₀ (vertexState 0)
    have hθ_eq : θ = μ' := by
      have heq (ε : ℝ) (h : hH.eigenProjection θ₀ (WithLp.toLp 2 (vertexState 0)) =
          ε • hH.eigenProjection θ₀ (WithLp.toLp 2 (vertexState 1))) : v 0 = ε * v 1 := by
        simpa [dotProduct, Fin.sum_univ_two, vertexState_apply] using
          (eigenProjection_eq_smul_iff_forall_eigenvector hH (vertexState 0) (vertexState 1)
            θ₀ ε).mp h v hv_eig
      obtain ⟨ε, hε, hv01⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ v 0 = ε * v 1 := by
        rcases hproj with hpos | hneg
        · exact ⟨1, Or.inl rfl, heq 1 (by simpa using hpos)⟩
        · exact ⟨-1, Or.inr rfl, heq (-1) (by simpa using hneg)⟩
      have hv1_ne : v 1 ≠ 0 := fun h1 ↦ hv_ne (by ext i; fin_cases i <;> simp [hv01, h1])
      have hr0 := congrFun hv_eig 0; have hr1 := congrFun hv_eig 1
      simp only [H, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at hr0 hr1
      have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by
        rw [hv01] at hr0 hr1
        linear_combination ε * hr0 - hr1 - (θ + δ - θ₀) * v 1 * hε2 :
          (θ - μ') * v 1 = 0)).resolve_right hv1_ne)
    refine ⟨hθ_eq, (twoBlock_hasRealPSTAt_of_eq (θ + δ) ζ hζ t).mp ?_⟩
    simpa [H, hθ_eq] using hpst_at
  · rintro ⟨rfl, ht, k, rfl⟩
    exact (twoBlock_hasRealPSTAt_of_eq (θ + δ) ζ hζ _).mpr ⟨ht, k, rfl⟩

/-- **Theorem `\label{6t7}` (Existence of PST from a fixed state)**:
under the premise of Theorem `\label{6t5}` with eigenvalues `θ` of `M(G)` and `μ` of `M(Gᶜ)`,
`G.complementaryPrism` exhibits PST between `[u, 0]^T` and `[0, u]^T` iff `θ = μ`. -/
theorem complementaryPrism_hasRealPST_iff_of_fixedState {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {u : V → ℝ}
    (hu : IsRealPureState u) (hfix : IsFixedRealState (graphMatrix G kind) u)
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) {θ μ : ℝ} (hG : graphMatrix G kind *ᵥ u = θ • u)
    (hGc : graphMatrix Gᶜ kind *ᵥ u = μ • u) :
    HasRealPST (graphMatrix G.complementaryPrism kind) (Sum.elim u 0) (Sum.elim 0 u) ↔ θ = μ :=
  (hasRealPST_def _ _ _).trans
    ⟨fun ⟨t, ht⟩ ↦ ((complementaryPrism_hasRealPSTAt_iff_of_fixedState G kind hu hfix hu1
        hG hGc t).mp ht).1,
     fun hθμ ↦ ⟨Real.pi / 2, (complementaryPrism_hasRealPSTAt_iff_of_fixedState G kind hu hfix hu1
        hG hGc _).mpr ⟨hθμ, by positivity, 0, by norm_num⟩⟩⟩

/-- Odd positive multiples of `π / 2` yield PST when `θ = μ`. -/
theorem complementaryPrism_hasRealPSTAt_odd_pi_div_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {u : V → ℝ}
    (hu : IsRealPureState u) (hfix : IsFixedRealState (graphMatrix G kind) u)
    (hu1 : u ⬝ᵥ (1 : V → ℝ) = 0) {θ : ℝ} (hG : graphMatrix G kind *ᵥ u = θ • u)
    (hGc : graphMatrix Gᶜ kind *ᵥ u = θ • u) (k : ℕ) :
    HasRealPSTAt (graphMatrix G.complementaryPrism kind) (Sum.elim u 0) (Sum.elim 0 u)
      (((2 * (k : ℝ) + 1) * Real.pi) / 2) :=
  (complementaryPrism_hasRealPSTAt_iff_of_fixedState G kind hu hfix hu1 hG hGc _).mpr
    ⟨rfl, by positivity, (k : ℤ), by push_cast; rfl⟩

end ComplementaryPrismFixedState

/-! ### 3. Universal Laplacian PST in Complementary Prisms and `P_4` (`\label{5t4}`, L572) -/

section UniversalLaplacianPST

/-- **Theorem `\label{5t4}` (Universal Laplacian PST in complementary prisms)**:
for every simple graph `G` on a nonempty finite vertex type `V`, `G.complementaryPrism` exhibits
Laplacian PST between `(1 / √|V|) [1, 0]^T` and `(1 / √|V|) [0, 1]^T` at `(2k + 1) π / 2`. -/
theorem complementaryPrism_ones_lap_pstAt {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    let u : V → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card V)
    HasRealPSTAt (graphMatrix G.complementaryPrism .lap) (Sum.elim u 0) (Sum.elim 0 u)
      (((2 * (k : ℝ) + 1) * Real.pi) / 2) := by
  intro u
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hu_pure : IsRealPureState u := by
    rw [isRealPureState_def]; simp only [u, dotProduct, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, one_div_mul_one_div, Real.mul_self_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have h1_eq : u = (1 / Real.sqrt (Fintype.card V) : ℝ) • (1 : V → ℝ) := by ext v; simp [u]
  have hG : graphMatrix G .lap *ᵥ u = (0 : ℝ) • u := by
    rw [graphMatrix_lap, h1_eq, Matrix.mulVec_smul, G.lapMatrix_mulVec_one_eq_zero ℝ]; simp
  have hGc : graphMatrix Gᶜ .lap *ᵥ u = (0 : ℝ) • u := by
    rw [graphMatrix_lap, h1_eq, Matrix.mulVec_smul, Gᶜ.lapMatrix_mulVec_one_eq_zero ℝ]; simp
  rw [← prismLiftMatrix_mulVec_zero u, ← prismLiftMatrix_mulVec_one u,
    ← intertwine_hasRealPSTAt_iff (graphMatrix_complementaryPrism_intertwine G .lap hG hGc)
      (prismLiftMatrix_transpose_mul hu_pure)]
  simpa [prismDiagShift, prismOffDiagSign] using
    (twoBlock_hasRealPSTAt_of_eq 1 (-1) (Or.inr rfl) (((2 * (k : ℝ) + 1) * Real.pi) / 2)).mpr
      ⟨by positivity, (k : ℤ), by push_cast; rfl⟩

/-- **Theorem `\label{5t4}` (Existence of universal Laplacian PST)**. -/
theorem complementaryPrism_ones_lap_pst {V : Type*} [Nonempty V] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    let u : V → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card V)
    HasRealPST (graphMatrix G.complementaryPrism .lap) (Sum.elim u 0) (Sum.elim 0 u) :=
  (hasRealPST_def _ _ _).mpr ⟨Real.pi / 2, by simpa using complementaryPrism_ones_lap_pstAt G 0⟩

/-- **Example (L572)**: `pathGraph 4` exhibits Laplacian PST between `plusState 0 3` and
`plusState 1 2` at time `π / 2`. -/
theorem pathGraph_four_lap_pst :
    HasRealPSTAt (graphMatrix (SimpleGraph.pathGraph 4) .lap)
      (plusState 0 3) (plusState 1 2) (Real.pi / 2) := by
  let G : SimpleGraph (Fin 2) := ⊤
  let u : Fin 2 → ℝ := fun _ ↦ 1 / Real.sqrt (Fintype.card (Fin 2))
  have hpst : HasRealPSTAt (graphMatrix G.complementaryPrism .lap) (Sum.elim (0 : Fin 2 → ℝ) u)
      (Sum.elim u (0 : Fin 2 → ℝ)) (Real.pi / 2) := by
    have h0 := complementaryPrism_ones_lap_pstAt G 0
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul] at h0
    exact h0.symm (graphMatrix_isHermitian G.complementaryPrism .lap)
  let e := SimpleGraph.topFinTwoComplementaryPrismIsoPathGraphFour
  have htr := (iso_hasRealPSTAt_iff e .lap (Sum.elim (0 : Fin 2 → ℝ) u)
    (Sum.elim u (0 : Fin 2 → ℝ)) (Real.pi / 2)).mp hpst
  rwa [show Sum.elim (0 : Fin 2 → ℝ) u ∘ e.symm = plusState (0 : Fin 4) 3 from by
      ext i; fin_cases i <;> simp [e, u, plusState_apply],
    show Sum.elim u (0 : Fin 2 → ℝ) ∘ e.symm = plusState (1 : Fin 4) 2 from by
      ext i; fin_cases i <;> simp [e, u, plusState_apply]] at htr

end UniversalLaplacianPST

/-! ### 4. Example L601 and Figure `\label{5fig1}` (`C_4 \overline{C_4}` and Extension) -/

section CycleFourExamples

private lemma cycleFour_adj_decide (i j : Fin 4) :
    (SimpleGraph.cycleGraph 4).Adj i j ↔
      ((i = 0 ∧ (j = 1 ∨ j = 3)) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨
       (i = 2 ∧ (j = 1 ∨ j = 3)) ∨ (i = 3 ∧ (j = 0 ∨ j = 2))) := by
  fin_cases i <;> fin_cases j <;> decide

private lemma cycleFour_degree_eq_two (i : Fin 4) : (SimpleGraph.cycleGraph 4).degree i = 2 := by
  fin_cases i <;> simp [SimpleGraph.cycleGraph_degree_three_le]

private lemma pairState_cycleFour_adj_mulVec :
    (SimpleGraph.cycleGraph 4).adjMatrix ℝ *ᵥ pairState (0 : Fin 4) 2 =
      (0 : ℝ) • pairState (0 : Fin 4) 2 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    SimpleGraph.adjMatrix_apply, cycleFour_adj_decide, pairState_apply]

private lemma pairState_cycleFour_lap_mulVec :
    (SimpleGraph.cycleGraph 4).lapMatrix ℝ *ᵥ pairState (0 : Fin 4) 2 =
      (2 : ℝ) • pairState (0 : Fin 4) 2 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply,
    cycleFour_degree_eq_two, cycleFour_adj_decide, pairState_apply]

private lemma pairState_cycleFour_signless_mulVec :
    (SimpleGraph.cycleGraph 4).signlessLapMatrix ℝ *ᵥ pairState (0 : Fin 4) 2 =
      (2 : ℝ) • pairState (0 : Fin 4) 2 := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
    SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix, cycleFour_degree_eq_two,
    cycleFour_adj_decide, pairState_apply]

private lemma pairState_cycleFour_compl_lap_mulVec :
    graphMatrix (SimpleGraph.cycleGraph 4)ᶜ .lap *ᵥ pairState (0 : Fin 4) 2 =
      (2 : ℝ) • pairState (0 : Fin 4) 2 := by
  rw [graphMatrix_lap,
    (SimpleGraph.cycleGraph 4).lapMatrix_compl_mulVec_of_dotProduct_ones_eq_zero
      (pairState_dotProduct_ones 0 2) pairState_cycleFour_lap_mulVec]
  norm_num

/-- On `cycleGraph 4`, `pairState 0 2` is a fixed state relative to `A`, `L`, and `Q`. -/
theorem pairState_cycleFour_isFixedRealState (kind : GraphMatrixKind) :
    IsFixedRealState (graphMatrix (SimpleGraph.cycleGraph 4) kind) (pairState 0 2) := by
  rw [isFixedRealState_iff_eigenvector (graphMatrix_isHermitian _ kind)]
  refine ⟨(isRealPureState_pairState (by decide : (0 : Fin 4) ≠ 2)).ne_zero, ?_⟩
  cases kind
  · rw [graphMatrix_adj]; exact ⟨0, pairState_cycleFour_adj_mulVec⟩
  · rw [graphMatrix_lap]; exact ⟨2, pairState_cycleFour_lap_mulVec⟩
  · rw [graphMatrix_signless]; exact ⟨2, pairState_cycleFour_signless_mulVec⟩

/-- **Example (L601) & Figure `\label{5fig1}`**: `C_4 \overline{C_4}` exhibits fractional revival
from `[pairState 0 2, 0]^T` to `[0, pairState 0 2]^T` with respect to `A`, `L`, and `Q`. -/
theorem cycleFour_complementaryPrism_hasFractionalRevival (kind : GraphMatrixKind) :
    HasFractionalRevival (graphMatrix (SimpleGraph.cycleGraph 4).complementaryPrism kind)
      (Sum.elim (pairState (0 : Fin 4) 2) 0)
      (Sum.elim 0 (pairState (0 : Fin 4) 2)) :=
  complementaryPrism_hasFractionalRevival_of_fixedState (SimpleGraph.cycleGraph 4) kind
    (isRealPureState_pairState (by decide)) (pairState_cycleFour_isFixedRealState kind)
    (pairState_dotProduct_ones 0 2)

/-- **Example (L601)**: at `t = π / 2`, `C_4 \overline{C_4}` exhibits Laplacian PST between
`[pairState 0 2, 0]^T` and `[0, pairState 0 2]^T`. -/
theorem cycleFour_complementaryPrism_lap_pst :
    HasRealPSTAt (graphMatrix (SimpleGraph.cycleGraph 4).complementaryPrism .lap)
      (Sum.elim (pairState (0 : Fin 4) 2) 0)
      (Sum.elim 0 (pairState (0 : Fin 4) 2)) (Real.pi / 2) := by
  have hG : graphMatrix (SimpleGraph.cycleGraph 4) .lap *ᵥ pairState (0 : Fin 4) 2 =
      (2 : ℝ) • pairState (0 : Fin 4) 2 := by
    rw [graphMatrix_lap]; exact pairState_cycleFour_lap_mulVec
  simpa using complementaryPrism_hasRealPSTAt_odd_pi_div_two (SimpleGraph.cycleGraph 4) .lap
    (isRealPureState_pairState (by decide)) (pairState_cycleFour_isFixedRealState .lap)
    (pairState_dotProduct_ones 0 2) hG pairState_cycleFour_compl_lap_mulVec 0

/-- Two-vertex extension `X` of `C_4 \overline{C_4}` from Example (L601): vertex `.inr 0` is
adjacent to all `.inl (.inl x)` (`C_4`) and `.inr 1` is adjacent to all `.inl (.inr x)`
(`\overline{C_4}`). -/
def fig5ExtGraph : SimpleGraph ((Fin 4 ⊕ Fin 4) ⊕ Fin 2) where
  Adj
    | .inl a, .inl b => (SimpleGraph.cycleGraph 4).complementaryPrism.Adj a b
    | .inl (.inl _), .inr e => e = 0 | .inl (.inr _), .inr e => e = 1
    | .inr e, .inl (.inl _) => e = 0 | .inr e, .inl (.inr _) => e = 1
    | .inr _, .inr _ => False
  symm := ⟨by rintro ((a | a) | u) ((b | b) | v) h <;>
    first | exact (SimpleGraph.cycleGraph 4).complementaryPrism.adj_symm h | exact h⟩
  loopless := ⟨by rintro ((a | a) | u) h <;>
    first | exact (SimpleGraph.cycleGraph 4).complementaryPrism.loopless.irrefl _ h | exact h⟩

@[simp, grind =] theorem fig5ExtGraph_adj_inl_inl (a b : Fin 4 ⊕ Fin 4) :
    fig5ExtGraph.Adj (.inl a) (.inl b) ↔
      (SimpleGraph.cycleGraph 4).complementaryPrism.Adj a b := by rfl
@[simp, grind =] theorem fig5ExtGraph_adj_inl_inl_inr (a : Fin 4) (e : Fin 2) :
    fig5ExtGraph.Adj (.inl (.inl a)) (.inr e) ↔ e = 0 := by rfl
@[simp, grind =] theorem fig5ExtGraph_adj_inl_inr_inr (a : Fin 4) (e : Fin 2) :
    fig5ExtGraph.Adj (.inl (.inr a)) (.inr e) ↔ e = 1 := by rfl
@[simp, grind =] theorem fig5ExtGraph_adj_inr_inl_inl (e : Fin 2) (a : Fin 4) :
    fig5ExtGraph.Adj (.inr e) (.inl (.inl a)) ↔ e = 0 := by rfl
@[simp, grind =] theorem fig5ExtGraph_adj_inr_inl_inr (e : Fin 2) (a : Fin 4) :
    fig5ExtGraph.Adj (.inr e) (.inl (.inr a)) ↔ e = 1 := by rfl
@[simp] theorem not_fig5ExtGraph_adj_inr_inr (u v : Fin 2) :
    ¬ fig5ExtGraph.Adj (.inr u) (.inr v) := by intro h; exact h

instance instDecidableRelFig5ExtGraphAdj : DecidableRel fig5ExtGraph.Adj
  | .inl a, .inl b => decidable_of_iff _ (fig5ExtGraph_adj_inl_inl a b).symm
  | .inl (.inl a), .inr e => decidable_of_iff _ (fig5ExtGraph_adj_inl_inl_inr a e).symm
  | .inl (.inr a), .inr e => decidable_of_iff _ (fig5ExtGraph_adj_inl_inr_inr a e).symm
  | .inr e, .inl (.inl a) => decidable_of_iff _ (fig5ExtGraph_adj_inr_inl_inl e a).symm
  | .inr e, .inl (.inr a) => decidable_of_iff _ (fig5ExtGraph_adj_inr_inl_inr e a).symm
  | .inr u, .inr v =>
    decidable_of_iff False (iff_false_intro (not_fig5ExtGraph_adj_inr_inr u v)).symm

private lemma fig5ExtGraph_degree_inl (x : Fin 4 ⊕ Fin 4) :
    fig5ExtGraph.degree (.inl x) =
      (SimpleGraph.cycleGraph 4).complementaryPrism.degree x + 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  let nbrs := ((SimpleGraph.cycleGraph 4).complementaryPrism.neighborFinset x).map
    ⟨(Sum.inl : Fin 4 ⊕ Fin 4 → (Fin 4 ⊕ Fin 4) ⊕ Fin 2), Sum.inl_injective⟩
  have heq : fig5ExtGraph.neighborFinset (.inl x) =
      insert (.inr (match x with | .inl _ => 0 | .inr _ => 1)) nbrs := by
    ext (y | e)
    · simp [nbrs, SimpleGraph.mem_neighborFinset]
    · rcases x with a | a <;> fin_cases e <;> simp [nbrs, SimpleGraph.mem_neighborFinset]
  rw [heq, Finset.card_insert_of_notMem (by simp [nbrs]), Finset.card_map]

private lemma fig5ExtGraph_matrix_fromBlocks (kind : GraphMatrixKind) :
    ∃ (B : Matrix (Fin 4 ⊕ Fin 4) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ),
      graphMatrix fig5ExtGraph kind = Matrix.fromBlocks
        (graphMatrix (SimpleGraph.cycleGraph 4).complementaryPrism kind +
          prismDiagShift kind • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)) B Bᵀ F ∧
      (∀ x : Fin 4, ∀ e : Fin 2, B (.inl x) e = if e = 0 then prismOffDiagSign kind else 0) ∧
      (∀ x : Fin 4, ∀ e : Fin 2, B (.inr x) e = if e = 1 then prismOffDiagSign kind else 0) := by
  let B : Matrix (Fin 4 ⊕ Fin 4) (Fin 2) ℝ :=
    fun p e ↦ if fig5ExtGraph.Adj (.inl p) (.inr e) then prismOffDiagSign kind else 0
  have hBinl (x : Fin 4) (e : Fin 2) :
      B (.inl x) e = if e = 0 then prismOffDiagSign kind else 0 := by
    by_cases he : e = 0 <;> simp [B, he]
  have hBinr (x : Fin 4) (e : Fin 2) :
      B (.inr x) e = if e = 1 then prismOffDiagSign kind else 0 := by
    by_cases he : e = 1 <;> simp [B, he]
  cases kind
  · refine ⟨B, 0, ?_, hBinl, hBinr⟩
    rw [graphMatrix_adj, graphMatrix_adj]
    ext (u | e) (v | f) <;> simp [B, Matrix.fromBlocks, Matrix.transpose,
      SimpleGraph.adjMatrix_apply, prismDiagShift, prismOffDiagSign, fig5ExtGraph.adj_comm]
  · refine ⟨B, fun e₁ e₂ ↦ (if e₁ = e₂ then (fig5ExtGraph.degree (.inr e₁) : ℝ) else 0) -
        (if fig5ExtGraph.Adj (.inr e₁) (.inr e₂) then 1 else 0), ?_, hBinl, hBinr⟩
    rw [graphMatrix_lap, graphMatrix_lap]
    ext (u | e) (v | f) <;> simp [B, Matrix.fromBlocks, Matrix.transpose, SimpleGraph.lapMatrix,
      SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, Matrix.diagonal_apply, Matrix.one_apply,
      prismDiagShift, prismOffDiagSign, fig5ExtGraph_degree_inl, fig5ExtGraph.adj_comm] <;>
      split_ifs <;> ring
  · refine ⟨B, fun e₁ e₂ ↦ (if e₁ = e₂ then (fig5ExtGraph.degree (.inr e₁) : ℝ) else 0) +
        (if fig5ExtGraph.Adj (.inr e₁) (.inr e₂) then 1 else 0), ?_, hBinl, hBinr⟩
    rw [graphMatrix_signless, graphMatrix_signless]
    ext (u | e) (v | f) <;> simp [B, Matrix.fromBlocks, Matrix.transpose,
      SimpleGraph.signlessLapMatrix_def, SimpleGraph.degMatrix, Matrix.diagonal_apply,
      Matrix.one_apply, prismDiagShift, prismOffDiagSign, fig5ExtGraph_degree_inl,
      fig5ExtGraph.adj_comm]; split_ifs <;> ring

private lemma fig5ExtGraph_intertwine (kind : GraphMatrixKind) :
    let u := pairState (0 : Fin 4) 2
    ∃ (θ μ : ℝ) (B : Matrix (Fin 4 ⊕ Fin 4) (Fin 2) ℝ) (F : Matrix (Fin 2) (Fin 2) ℝ),
      let H := !![θ + prismDiagShift kind + prismDiagShift kind, prismOffDiagSign kind;
        prismOffDiagSign kind, μ + prismDiagShift kind + prismDiagShift kind]
      graphMatrix fig5ExtGraph kind = Matrix.fromBlocks
        (graphMatrix (SimpleGraph.cycleGraph 4).complementaryPrism kind +
          prismDiagShift kind • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)) B Bᵀ F ∧
      (graphMatrix (SimpleGraph.cycleGraph 4).complementaryPrism kind +
        prismDiagShift kind • (1 : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℝ)) *
          prismLiftMatrix u = prismLiftMatrix u * H ∧
      (∀ j : Fin 2, Bᵀ *ᵥ (prismLiftMatrix u *ᵥ vertexState j) = 0) ∧
      graphMatrix (SimpleGraph.cycleGraph 4) kind *ᵥ u = θ • u ∧
      graphMatrix (SimpleGraph.cycleGraph 4)ᶜ kind *ᵥ u = μ • u := by
  intro u
  have hu1 : u ⬝ᵥ (1 : Fin 4 → ℝ) = 0 := pairState_dotProduct_ones 0 2
  obtain ⟨_, θ, hG⟩ := (isFixedRealState_iff_eigenvector (graphMatrix_isHermitian _ kind) u).mp
    (pairState_cycleFour_isFixedRealState kind)
  obtain ⟨μ, hGc⟩ := exists_compl_eigenvector_of_dotProduct_ones_eq_zero
    (SimpleGraph.cycleGraph 4) kind hu1 hG
  obtain ⟨B, F, hX, hBinl, hBinr⟩ := fig5ExtGraph_matrix_fromBlocks kind
  refine ⟨θ, μ, B, F, hX, ?_, ?_, hG, hGc⟩
  · have hMQ := graphMatrix_complementaryPrism_intertwine (SimpleGraph.cycleGraph 4) kind hG hGc
    rw [Matrix.add_mul, hMQ, Matrix.smul_mul, Matrix.one_mul]
    refine Matrix.ext fun p ↦ Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      rcases p with a | a <;> simp [Matrix.mul_apply, prismLiftMatrix] <;> ring
  · have hsum : ∑ x : Fin 4, u x = 0 := by simpa [dotProduct] using hu1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> ext e
    · rw [prismLiftMatrix_mulVec_zero]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hBinl, ← Finset.mul_sum, hsum]
    · rw [prismLiftMatrix_mulVec_one]
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hBinr, ← Finset.mul_sum, hsum]

/-- **Example (L601) — Extended graph `X`**: adjoining vertices `u` and `v` adjacent to `C_4`
and `\overline{C_4}` preserves fractional revival for `A`, `L`, and `Q` via Theorem `\label{6t4}`
(noting the `+ I` shift on `C_4 \overline{C_4}` for `L` and `Q`). -/
theorem fig5ExtGraph_hasFractionalRevival (kind : GraphMatrixKind) :
    HasFractionalRevival (graphMatrix fig5ExtGraph kind)
      (Sum.elim (Sum.elim (pairState (0 : Fin 4) 2) 0) 0)
      (Sum.elim (Sum.elim 0 (pairState (0 : Fin 4) 2)) 0) := by
  obtain ⟨θ, μ, B, F, hX, hMQ, hBQ, _, _⟩ := fig5ExtGraph_intertwine kind
  rw [hX, ← prismLiftMatrix_mulVec_zero (pairState 0 2),
    ← prismLiftMatrix_mulVec_one (pairState 0 2), ← fromBlocks_hasFractionalRevival_iff B F hMQ
      (prismLiftMatrix_transpose_mul (isRealPureState_pairState (by decide))) hBQ]
  exact twoBlock_hasFractionalRevival (θ + prismDiagShift kind + prismDiagShift kind)
    (μ + prismDiagShift kind + prismDiagShift kind)
    (prismOffDiagSign kind) (prismOffDiagSign_sq kind)

/-- **Example (L601) — Extended graph `X` PST**: `fig5ExtGraph` exhibits Laplacian PST at
`t = π / 2` between `[pairState 0 2, 0, 0]^T` and `[0, pairState 0 2, 0]^T`. -/
theorem fig5ExtGraph_lap_pst :
    HasRealPSTAt (graphMatrix fig5ExtGraph .lap)
      (Sum.elim (Sum.elim (pairState (0 : Fin 4) 2) 0) 0)
      (Sum.elim (Sum.elim 0 (pairState (0 : Fin 4) 2)) 0) (Real.pi / 2) := by
  obtain ⟨θ, μ, B, F, hX, hMQ, hBQ, hG, hGc⟩ := fig5ExtGraph_intertwine .lap
  have hu0 : pairState (0 : Fin 4) 2 0 ≠ 0 := by simp [pairState_apply]
  have hθ2 : θ = 2 := mul_right_cancel₀ hu0 <| congrFun
    ((by rw [graphMatrix_lap] at hG; exact hG.symm.trans pairState_cycleFour_lap_mulVec :
      θ • pairState (0 : Fin 4) 2 = (2 : ℝ) • pairState 0 2)) 0
  have hμ2 : μ = 2 :=
    mul_right_cancel₀ hu0 (congrFun (hGc.symm.trans pairState_cycleFour_compl_lap_mulVec) 0)
  rw [hX, ← prismLiftMatrix_mulVec_zero (pairState 0 2),
    ← prismLiftMatrix_mulVec_one (pairState 0 2), ← fromBlocks_hasRealPSTAt_iff B F hMQ
      (prismLiftMatrix_transpose_mul (isRealPureState_pairState (by decide))) hBQ (Real.pi / 2),
    hθ2, hμ2]
  simpa [prismDiagShift, prismOffDiagSign, show (2 + 1 + 1 : ℝ) = 4 by norm_num] using
    (twoBlock_hasRealPSTAt_of_eq 4 (-1) (Or.inr rfl) (Real.pi / 2)).mpr
      ⟨by positivity, 0, by norm_num⟩

end CycleFourExamples

/-! ### 5. Twins, Complete-Graph Coronas, and Complete Bipartite Prisms
(Corollary `\label{6c3}`, Example `\label{5ex3}`, and Example L611) -/

section TwinsCoronaBipartite

private lemma pairState_adj_mulVec_of_isTwin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a b : V} (htwin : G.IsTwin a b) :
    G.adjMatrix ℝ *ᵥ pairState a b = (if G.Adj a b then (-1 : ℝ) else 0) • pairState a b := by
  obtain ⟨_, hall⟩ := (G.isTwin_iff_forall_adj_of_ne a b).mp htwin
  ext v
  have hmul : (G.adjMatrix ℝ *ᵥ pairState a b) v =
      (1 / Real.sqrt 2) * ((if G.Adj v a then 1 else 0) - if G.Adj v b then 1 else 0) := by
    simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, pairState_apply]
    simp_rw [mul_left_comm (if G.Adj v _ then (1 : ℝ) else 0) (1 / Real.sqrt 2),
      ← Finset.mul_sum, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; split_ifs <;> ring
  rw [hmul, Pi.smul_apply, smul_eq_mul, pairState_apply, mul_left_comm]; congr 1
  by_cases hva : v = a
  · subst hva; simp only [G.loopless.irrefl v, ↓reduceIte, htwin.ne, zero_sub]; split_ifs <;> simp
  · by_cases hvb : v = b
    · subst hvb; simp only [G.loopless.irrefl v, ↓reduceIte, htwin.ne.symm, sub_zero,
        G.adj_comm v a]; split_ifs <;> simp
    · simp [hva, hvb, G.adj_comm v a, G.adj_comm v b, hall v hva hvb]

/-- If `a` and `b` are twins in `G`, then `pairState a b` is a fixed state relative to
`A(G)`, `L(G)`, and `Q(G)`. -/
theorem pairState_isFixedRealState_of_isTwin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {a b : V}
    (htwin : G.IsTwin a b) :
    IsFixedRealState (graphMatrix G kind) (pairState a b) := by
  have hdeg : G.degree a = G.degree b := by
    have h := (G.twinSwapIso (Or.inr htwin)).degree_eq a
    rw [SimpleGraph.twinSwapIso_apply_left] at h; exact h.symm
  have hadj := pairState_adj_mulVec_of_isTwin G htwin
  have hdeg_vec : G.degMatrix ℝ *ᵥ pairState a b = (G.degree a : ℝ) • pairState a b := by
    ext v; simp only [SimpleGraph.degMatrix, Matrix.mulVec_diagonal, pairState_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hva : v = a
    · subst hva; ring
    · by_cases hvb : v = b
      · subst hvb; rw [hdeg]
      · simp [hva, hvb]
  have heig : ∃ θ : ℝ, graphMatrix G kind *ᵥ pairState a b = θ • pairState a b := by
    cases kind
    · rw [graphMatrix_adj]; exact ⟨_, hadj⟩
    · refine ⟨(G.degree a : ℝ) - (if G.Adj a b then (-1 : ℝ) else 0), ?_⟩
      rw [graphMatrix_lap, SimpleGraph.lapMatrix, Matrix.sub_mulVec, hdeg_vec, hadj, sub_smul]
    · refine ⟨(G.degree a : ℝ) + (if G.Adj a b then (-1 : ℝ) else 0), ?_⟩
      rw [graphMatrix_signless, SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, hdeg_vec,
        hadj, add_smul]
  exact (isFixedRealState_iff_eigenvector (graphMatrix_isHermitian G kind) _).mpr
    ⟨(isRealPureState_pairState htwin.ne).ne_zero, heig⟩

/-- **Corollary `\label{6c3}` (Fractional revival from twin vertices)**:
if `a` and `b` are twins in `G`, then `G.complementaryPrism` exhibits fractional revival from
`[pairState a b, 0]^T` to `[0, pairState a b]^T` relative to `A`, `L`, and `Q`. -/
theorem complementaryPrism_hasFractionalRevival_of_isTwin {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (kind : GraphMatrixKind) {a b : V}
    (htwin : G.IsTwin a b) :
    HasFractionalRevival (graphMatrix G.complementaryPrism kind)
      (Sum.elim (pairState a b) 0) (Sum.elim 0 (pairState a b)) :=
  complementaryPrism_hasFractionalRevival_of_fixedState G kind
    (isRealPureState_pairState htwin.ne) (pairState_isFixedRealState_of_isTwin G kind htwin)
    (pairState_dotProduct_ones a b)

/-- Explicit graph isomorphism `(⊤ : SimpleGraph (Fin n)).complementaryPrism ≃g
(⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph (Fin 1))` (Example `\label{5ex3}`). -/
def top_complementaryPrismIsoCorona (n : ℕ) :
    (⊤ : SimpleGraph (Fin n)).complementaryPrism ≃g
      (⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph (Fin 1)) where
  toFun | .inl u => .inl u | .inr u => .inr (u, 0)
  invFun | .inl u => .inl u | .inr (u, _) => .inr u
  left_inv := by rintro (u | u) <;> rfl
  right_inv := by rintro (u | ⟨u, w⟩) <;> first | rfl | (fin_cases w; rfl)
  map_rel_iff' {x y} := by rcases x with u | u <;> rcases y with v | v <;> simp

@[simp, grind =] theorem top_complementaryPrismIsoCorona_apply_inl (n : ℕ) (u : Fin n) :
    top_complementaryPrismIsoCorona n (.inl u) = .inl u := by rfl
@[simp, grind =] theorem top_complementaryPrismIsoCorona_apply_inr (n : ℕ) (u : Fin n) :
    top_complementaryPrismIsoCorona n (.inr u) = .inr (u, 0) := by rfl
@[simp, grind =] theorem top_complementaryPrismIsoCorona_symm_apply_inl (n : ℕ) (u : Fin n) :
    (top_complementaryPrismIsoCorona n).symm (.inl u) = .inl u := by rfl
@[simp, grind =] theorem top_complementaryPrismIsoCorona_symm_apply_inr (n : ℕ) (u : Fin n)
    (w : Fin 1) : (top_complementaryPrismIsoCorona n).symm (.inr (u, w)) = .inr u := by rfl

private lemma top_isTwin {V : Type*} {a b : V} (hab : a ≠ b) : (⊤ : SimpleGraph V).IsTwin a b :=
  Or.inr ⟨hab, by ext w; simp⟩

/-- **Example `\label{5ex3}` (Corona product `K_n ∘ K_1`)**: for distinct `a, b : Fin n`,
`(⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph (Fin 1))` exhibits fractional revival from
`Sum.inl`-supported `pairState a b` to `Sum.inr`-supported `pairState a b` for `A`, `L`, `Q`. -/
theorem complete_corona_hasFractionalRevival (n : ℕ) (kind : GraphMatrixKind)
    {a b : Fin n} (hab : a ≠ b) :
    HasFractionalRevival
      (graphMatrix ((⊤ : SimpleGraph (Fin n)).corona (⊤ : SimpleGraph (Fin 1))) kind)
      (Sum.elim (pairState a b) 0)
      (Sum.elim 0 (fun p : Fin n × Fin 1 ↦ pairState a b p.1)) := by
  have htr := (iso_hasFractionalRevival_iff (top_complementaryPrismIsoCorona n) kind
    (Sum.elim (pairState a b) (0 : Fin n → ℝ))
    (Sum.elim (0 : Fin n → ℝ) (pairState a b))).mp
      (complementaryPrism_hasFractionalRevival_of_isTwin
        (⊤ : SimpleGraph (Fin n)) kind (top_isTwin hab))
  rwa [show Sum.elim (pairState a b) (0 : Fin n → ℝ) ∘
        (top_complementaryPrismIsoCorona n).symm =
        Sum.elim (pairState a b) (0 : (Fin n × Fin 1) → ℝ) from by ext (u | ⟨u, w⟩) <;> rfl,
    show Sum.elim (0 : Fin n → ℝ) (pairState a b) ∘
        (top_complementaryPrismIsoCorona n).symm =
        Sum.elim (0 : Fin n → ℝ) (fun p : Fin n × Fin 1 ↦ pairState a b p.1) from by
      ext (u | ⟨u, w⟩) <;> rfl] at htr

/-- Distinct vertices in the left part of `completeBipartiteGraph α β` are twins. -/
theorem completeBipartiteGraph_isTwin_inl {α β : Type*} {a b : α} (hab : a ≠ b) :
    (completeBipartiteGraph α β).IsTwin (.inl a) (.inl b) :=
  Or.inl ⟨fun h ↦ hab (Sum.inl.inj h), by ext (x | y) <;> simp⟩

/-- Distinct vertices in the right part of `completeBipartiteGraph α β` are twins. -/
theorem completeBipartiteGraph_isTwin_inr {α β : Type*} {a b : β} (hab : a ≠ b) :
    (completeBipartiteGraph α β).IsTwin (.inr a) (.inr b) :=
  Or.inl ⟨fun h ↦ hab (Sum.inr.inj h), by ext (x | y) <;> simp⟩

/-- **Example (L611, left part)**: for distinct `a, b : Fin m`, the complementary prism of
`completeBipartiteGraph (Fin m) (Fin n)` exhibits fractional revival from
`[pairState (.inl a) (.inl b), 0]^T` to `[0, pairState (.inl a) (.inl b)]^T` for `A, L, Q`. -/
theorem completeBipartite_complementaryPrism_hasFractionalRevival (m n : ℕ)
    (kind : GraphMatrixKind) [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {a b : Fin m} (hab : a ≠ b) :
    HasFractionalRevival
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism kind)
      (Sum.elim (pairState (.inl a : Fin m ⊕ Fin n) (.inl b)) 0)
      (Sum.elim 0 (pairState (.inl a : Fin m ⊕ Fin n) (.inl b))) :=
  complementaryPrism_hasFractionalRevival_of_isTwin
    (completeBipartiteGraph (Fin m) (Fin n)) kind (completeBipartiteGraph_isTwin_inl hab)

/-- **Example (L611, right part)**: for distinct `a, b : Fin n`, the complementary prism of
`completeBipartiteGraph (Fin m) (Fin n)` exhibits fractional revival from
`[pairState (.inr a) (.inr b), 0]^T` to `[0, pairState (.inr a) (.inr b)]^T` for `A, L, Q`. -/
theorem completeBipartite_complementaryPrism_hasFractionalRevival_inr (m n : ℕ)
    (kind : GraphMatrixKind) [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj]
    {a b : Fin n} (hab : a ≠ b) :
    HasFractionalRevival
      (graphMatrix (completeBipartiteGraph (Fin m) (Fin n)).complementaryPrism kind)
      (Sum.elim (pairState (.inr a : Fin m ⊕ Fin n) (.inr b)) 0)
      (Sum.elim 0 (pairState (.inr a : Fin m ⊕ Fin n) (.inr b))) :=
  complementaryPrism_hasFractionalRevival_of_isTwin
    (completeBipartiteGraph (Fin m) (Fin n)) kind (completeBipartiteGraph_isTwin_inr hab)

end TwinsCoronaBipartite

end Papers.arxiv_2609_12725
