module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_25631.TensorTrain
public import Papers.arxiv_2604_25631.VCPseudoDim
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Papers.arxiv_2604_25631.WarrenBound

/-!
# Tensor-Network and Tensor-Train Pseudo-Dimension Bounds

This module formalizes Section 7 (`thm:tn_pdim`, `cor:tt_pdim`, and Remark 7.1) of
Nair & Ferrie (`arXiv:2604.25631`), "Local tensor-train surrogates for quantum learning models":

- `TensorNetworkGraph`: genuine finite tensor-network structure $G = (V, E, \mathrm{dim})$ with
  vertex incidences, open (uncontracted) mode edges, total real core parameter count
  $N_G = \sum_{v \in V} \prod_{e \ni v} \mathrm{dim}(e)$, tensor contraction `tnContract`, and
  associated regression class `tnRegressionClass`.
- `pdim_tnRegression_le` (**Theorem `thm:tn_pdim`**, Khavari & Rabusseau 2021, Thm. 2):
  $\mathrm{Pdim}(\mathcal{H}_G^{\mathrm{regression}}) \le 2 N_G \ln(12 |V|)$.
- `ttTensorNetworkGraph`, `ttParamCount`, and `ttUnconstrainedClass`: canonical order-$N$
  tensor-train realization as a path tensor network with $N_G = \sum_{k=1}^N (p+1) r_{k-1} r_k$.
- `pdim_ttUnconstrainedClass_le` and `pdim_ttHypClass_le` (**Corollary `cor:tt_pdim`**):
  $\mathrm{Pdim}(\mathcal{H}_{\mathrm{TT}}^{\mathrm{regression}}) \le 2 N_G \ln(12 N)$ and
  $\mathrm{Pdim}(\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)) \le 2 N (p+1) \chi^2 \ln(12 N)$
  for $\chi \ge 1$.
- `pdim_sqLoss_ttHypClass_le` (Remark 7.1): explicit pseudo-dimension bound for the TT
  squared-loss class $\mathcal{G} = \{(x, y) \mapsto (h(x) - y)^2 :
  h \in \mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)\}$.

All results are proved unconditionally under standard Lean axioms via `WarrenBound`.
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators

/-! ### General Tensor-Network Structure and Contraction (`thm:tn_pdim`) -/

/-- A finite tensor-network structure $G = (V, E, \mathrm{dim})$ with vertex set `V`, edge set `E`,
edge dimensions `dim : E → ℕ`, vertex incidences `incident : V → Finset E`, and open (external)
mode edges `openEdges : Finset E`. -/
structure TensorNetworkGraph (V E : Type*) [Fintype V] [Fintype E] [DecidableEq E] where
  /-- Dimension of each edge (bond dimension for internal edges, mode size for open edges). -/
  dim : E → ℕ
  /-- Set of edges incident to each vertex (core tensor leg set). -/
  incident : V → Finset E
  /-- Set of open (uncontracted) edges indexing the contracted output tensor. -/
  openEdges : Finset E

namespace TensorNetworkGraph

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- Index set of entries of the core tensor at vertex `v`. -/
abbrev CoreIndex (G : TensorNetworkGraph V E) (v : V) : Type _ :=
  (e : G.incident v) → Fin (G.dim e.1)

/-- Disjoint union of all core tensor entry indices across all vertices of `G`. -/
abbrev ParamIndex (G : TensorNetworkGraph V E) : Type _ :=
  (v : V) × G.CoreIndex v

/-- Total number of real core parameters $N_G = \sum_{v \in V} \prod_{e \in \mathrm{incident}(v)}
\mathrm{dim}(e)$. -/
def numParams (G : TensorNetworkGraph V E) : ℕ :=
  ∑ v : V, ∏ e ∈ G.incident v, G.dim e

/-- Index set of open (uncontracted) mode assignments of `G`. -/
abbrev OpenIndex (G : TensorNetworkGraph V E) : Type _ :=
  (e : G.openEdges) → Fin (G.dim e.1)

/-- Index set of internal (contracted) bond assignments of `G`. -/
abbrev InternalIndex (G : TensorNetworkGraph V E) : Type _ :=
  (e : (Finset.univ \ G.openEdges : Finset E)) → Fin (G.dim e.1)

/-- Combine an open-edge assignment `α` and an internal-edge assignment `β` into a full edge
assignment on `E`. -/
def combineIndex (G : TensorNetworkGraph V E) (α : G.OpenIndex) (β : G.InternalIndex) (e : E) :
    Fin (G.dim e) :=
  if he : e ∈ G.openEdges then α ⟨e, he⟩
  else β ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_univ e, he⟩⟩

lemma card_paramIndex (G : TensorNetworkGraph V E) :
    Fintype.card G.ParamIndex = G.numParams := by
  classical
  simp only [ParamIndex, CoreIndex, numParams, Fintype.card_sigma, Fintype.card_pi,
    Fintype.card_fin]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.prod_coe_sort]

/-- Contract all internal edges of the tensor network `G` with core weights `w : G.ParamIndex → ℝ`
at open-edge multi-index `α : G.OpenIndex`. -/
def contract (G : TensorNetworkGraph V E) (w : G.ParamIndex → ℝ) (α : G.OpenIndex) : ℝ :=
  ∑ β : G.InternalIndex, ∏ v : V, w ⟨v, fun e ↦ G.combineIndex α β e.1⟩

/-- Tensor-network regression predictor $h_w(x) = \langle \mathcal{T}_G(w), \phi(x) \rangle$ for a
feature map `φ : X → G.OpenIndex → ℝ`. -/
def regressionEval {X : Type*} (G : TensorNetworkGraph V E) (φ : X → G.OpenIndex → ℝ)
    (w : G.ParamIndex → ℝ) (x : X) : ℝ :=
  ∑ α : G.OpenIndex, G.contract w α * φ x α

/-- Real-valued tensor-network regression hypothesis class
$\mathcal{H}_G^{\mathrm{regression}} = \{x \mapsto \langle \mathcal{T}_G(w), \phi(x) \rangle :
w \in \mathbb{R}^{N_G}\}$. -/
def regressionClass {X : Type*} (G : TensorNetworkGraph V E) (φ : X → G.OpenIndex → ℝ) :
    Set (X → ℝ) :=
  {h : X → ℝ | ∃ w : G.ParamIndex → ℝ, h = G.regressionEval φ w}

end TensorNetworkGraph

/-- Each tensor-network regression predictor $h_w(x)$ is a multilinear polynomial of total degree
at most $|V|$ in the $N_G$ real core parameters. -/
private lemma tnRegression_is_polyFamily {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : TensorNetworkGraph V E) (φ : X → G.OpenIndex → ℝ) :
    ∃ P : X → MvPolynomial (Fin G.numParams) ℝ,
      (∀ x, (P x).totalDegree ≤ Fintype.card V) ∧
      ∀ h ∈ G.regressionClass φ,
        ∃ w : Fin G.numParams → ℝ, ∀ x, h x = MvPolynomial.aeval w (P x) := by
  classical
  let eP : G.ParamIndex ≃ Fin G.numParams := Fintype.equivFinOfCardEq G.card_paramIndex
  let P : X → MvPolynomial (Fin G.numParams) ℝ := fun x ↦
    ∑ α : G.OpenIndex,
      MvPolynomial.C (φ x α) *
        ∑ β : G.InternalIndex,
          ∏ v : V, MvPolynomial.X (eP ⟨v, fun e ↦ G.combineIndex α β e.1⟩)
  refine ⟨P, ?_, ?_⟩
  · intro x
    refine MvPolynomial.totalDegree_finsetSum_le fun α _ ↦ ?_
    refine ((MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add])).trans ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun β _ ↦ ?_
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  · rintro h ⟨w, rfl⟩
    refine ⟨w ∘ eP.symm, fun x ↦ ?_⟩
    simp only [TensorNetworkGraph.regressionEval, TensorNetworkGraph.contract, P, map_sum,
      map_mul, MvPolynomial.aeval_C, map_prod, MvPolynomial.aeval_X, Function.comp_apply,
      Equiv.symm_apply_apply, Algebra.algebraMap_self, RingHom.id_apply]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _

/-- Finiteness of pseudo-dimension for any finite tensor-network regression class. -/
theorem hasFinitePseudoDim_tnRegression {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : TensorNetworkGraph V E) (φ : X → G.OpenIndex → ℝ) :
    HasFinitePseudoDim (G.regressionClass φ) :=
  hasFinitePseudoDim_of_polyFamily (tnRegression_is_polyFamily G φ)

/-- **Theorem `thm:tn_pdim` (TN pseudo-dimension via parameter count, Khavari & Rabusseau 2021,
Thm. 2)**: for any finite tensor-network structure $G = (V, E, \mathrm{dim})$ with $N_G$ real
core parameters and feature map $\phi$,
$\mathrm{Pdim}(\mathcal{H}_G^{\mathrm{regression}}) \le 2 N_G \ln(12 |V|)$. -/
theorem pdim_tnRegression_le {V E X : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : TensorNetworkGraph V E) (φ : X → G.OpenIndex → ℝ) :
    (pseudoDim (G.regressionClass φ) : ℝ) ≤
      2 * (G.numParams : ℝ) * Real.log (12 * (Fintype.card V : ℝ)) :=
  pseudoDim_of_polyFamily_le (tnRegression_is_polyFamily G φ)

/-! ### Tensor-Train Realization and Corollary `cor:tt_pdim` -/

/-- Order-$N$ tensor-train path graph with physical mode size $m = p + 1$ and bond dimensions
$r : \mathrm{Fin}(N + 1) \to \mathbb{N}$: vertex `k : Fin N` is incident to its open physical
mode edge `Sum.inl k` and its left/right bond edges `Sum.inr k.castSucc` and `Sum.inr k.succ`. -/
def ttTensorNetworkGraph (N p : ℕ) (r : Fin (N + 1) → ℕ) :
    TensorNetworkGraph (Fin N) (Fin N ⊕ Fin (N + 1)) where
  dim := Sum.elim (fun _ ↦ p + 1) r
  incident := fun k ↦ {Sum.inl k, Sum.inr k.castSucc, Sum.inr k.succ}
  openEdges := Finset.univ.image Sum.inl

/-- Total real core parameter count $N_G = \sum_{k=1}^N (p + 1) r_{k-1} r_k$ for an order-$N$
tensor train with mode size $p + 1$ and bond dimensions `r`. -/
def ttParamCount (N p : ℕ) (r : Fin (N + 1) → ℕ) : ℕ :=
  ∑ k : Fin N, (p + 1) * r k.castSucc * r k.succ

lemma ttTensorNetworkGraph_numParams (N p : ℕ) (r : Fin (N + 1) → ℕ) :
    (ttTensorNetworkGraph N p r).numParams = ttParamCount N p r := by
  unfold TensorNetworkGraph.numParams ttTensorNetworkGraph ttParamCount
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (Sum.inl k : Fin N ⊕ Fin (N + 1)) ≠ Sum.inr k.castSucc := Sum.inl_ne_inr
  have h2 : (Sum.inl k : Fin N ⊕ Fin (N + 1)) ≠ Sum.inr k.succ := Sum.inl_ne_inr
  have h3 : (Sum.inr k.castSucc : Fin N ⊕ Fin (N + 1)) ≠ Sum.inr k.succ := by
    intro heq
    have hval : k.1 = k.1 + 1 := congrArg Fin.val (Sum.inr.inj heq)
    omega
  rw [Finset.prod_insert (by simp [h1, h2]), Finset.prod_insert (by simp [h3]),
    Finset.prod_singleton]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- Canonical equivalence between the open-edge assignments of `ttTensorNetworkGraph N p r` and
`BoxIndex N p = Fin N → Fin (p + 1)`. -/
def ttOpenIndexEquiv (N p : ℕ) (r : Fin (N + 1) → ℕ) :
    (ttTensorNetworkGraph N p r).OpenIndex ≃ BoxIndex N p where
  toFun := fun α k ↦ α ⟨Sum.inl k, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
  invFun := fun α e ↦
    match e with
    | ⟨Sum.inl k, _⟩ => α k
    | ⟨Sum.inr j, hj⟩ => by
        exfalso
        simp only [ttTensorNetworkGraph, Finset.mem_image, Finset.mem_univ, true_and] at hj
        obtain ⟨k, hk⟩ := hj
        exact Sum.inl_ne_inr hk
  left_inv := fun α ↦ by
    funext ⟨e, he⟩
    cases e with
    | inl k => rfl
    | inr j =>
      exfalso
      simp only [ttTensorNetworkGraph, Finset.mem_image, Finset.mem_univ, true_and] at he
      obtain ⟨k, hk⟩ := he
      exact Sum.inl_ne_inr hk
  right_inv := fun α ↦ rfl

/-- Canonical equivalence between the internal-edge assignments of `ttTensorNetworkGraph N p r`
and bond-index paths `(j : Fin (N + 1)) → Fin (r j)`. -/
private def ttInternalIndexEquiv (N p : ℕ) (r : Fin (N + 1) → ℕ) :
    (ttTensorNetworkGraph N p r).InternalIndex ≃ ((j : Fin (N + 1)) → Fin (r j)) where
  toFun := fun β j ↦ β ⟨Sum.inr j, by
    simp only [ttTensorNetworkGraph, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
      true_and, not_exists]
    intro k hk
    exact Sum.inl_ne_inr hk⟩
  invFun := fun β e ↦
    match e with
    | ⟨Sum.inr j, _⟩ => β j
    | ⟨Sum.inl k, hk⟩ => by
        exfalso
        simp only [ttTensorNetworkGraph, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
          true_and, not_exists] at hk
        exact hk k rfl
  left_inv := fun β ↦ by
    funext ⟨e, he⟩
    cases e with
    | inr j => rfl
    | inl k =>
      exfalso
      simp only [ttTensorNetworkGraph, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image,
        true_and, not_exists] at he
      exact he k rfl
  right_inv := fun β ↦ rfl

/-- Feature map induced by the patch-local factorial Taylor embedding
$x \mapsto \Phi((x - x_0)/r)$ on the open indices of `ttTensorNetworkGraph`. -/
noncomputable def ttPatchFeatureMap {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ)
    (r : Fin (N + 1) → ℕ) (x : Fin N → ℝ) (α : (ttTensorNetworkGraph N p r).OpenIndex) : ℝ :=
  featureMap p (normalizedCoord x₀ rPatch x) (ttOpenIndexEquiv N p r α)

/-- Unconstrained TT regression class $\mathcal{H}_{\mathrm{TT}}^{\mathrm{regression}}$ of
predictors $x \mapsto \langle A(G), \Phi((x - x_0)/r) \rangle$ parameterized by TT cores with
bond dimensions `r` (Corollary `cor:tt_pdim`). -/
noncomputable def ttUnconstrainedClass {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ)
    (r : Fin (N + 1) → ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  (ttTensorNetworkGraph N p r).regressionClass (ttPatchFeatureMap x₀ rPatch p r)

/-- Matrix-product expansion as a sum over interior bond-index paths. -/
private lemma prefixProd_eq_sum_paths {N : ℕ} (r : Fin (N + 1) → ℕ)
    (M : (k : Fin N) → Matrix (Fin (r k.castSucc)) (Fin (r k.succ)) ℝ) :
    ∀ (m : Fin (N + 1)) (i₀ : Fin (r 0)) (im : Fin (r m)),
      (Fin.induction (motive := fun k : Fin (N + 1) ↦ Matrix (Fin (r 0)) (Fin (r k)) ℝ)
        (1 : Matrix (Fin (r 0)) (Fin (r 0)) ℝ) (fun k acc ↦ acc * M k) m) i₀ im =
      ∑ β : (j : Fin (m.1 + 1)) → Fin (r ⟨j.1, by omega⟩),
        if (β 0).1 = i₀.1 ∧ (β (Fin.last m.1)).1 = im.1 then
          ∏ k : Fin m.1, M ⟨k.1, by omega⟩ (β k.castSucc) (β k.succ)
        else 0 := by
  intro m
  refine Fin.induction (motive := fun m : Fin (N + 1) ↦
    ∀ (i₀ : Fin (r 0)) (im : Fin (r m)),
      (Fin.induction (motive := fun k : Fin (N + 1) ↦ Matrix (Fin (r 0)) (Fin (r k)) ℝ)
        (1 : Matrix (Fin (r 0)) (Fin (r 0)) ℝ) (fun k acc ↦ acc * M k) m) i₀ im =
      ∑ β : (j : Fin (m.1 + 1)) → Fin (r ⟨j.1, by omega⟩),
        if (β 0).1 = i₀.1 ∧ (β (Fin.last m.1)).1 = im.1 then
          ∏ k : Fin m.1, M ⟨k.1, by omega⟩ (β k.castSucc) (β k.succ)
        else 0) ?_ ?_ m
  · intro i₀ im
    change (1 : Matrix (Fin (r 0)) (Fin (r 0)) ℝ) i₀ im = _
    let e0 : ((j : Fin 1) → Fin (r ⟨j.1, by omega⟩)) ≃ Fin (r 0) :=
      { toFun := fun β ↦ β 0
        invFun := fun a j ↦
          have hj : (⟨j.1, by omega⟩ : Fin (N + 1)) = 0 :=
            Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
          Fin.cast (congrArg r hj.symm) a
        left_inv := fun β ↦ by
          funext j
          have hj : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt))
          subst hj; rfl
        right_inv := fun a ↦ rfl }
    refine Eq.trans ?_ (Fintype.sum_equiv e0 _
      (fun a ↦ if a.1 = i₀.1 ∧ a.1 = im.1 then (1 : ℝ) else 0)
      (fun β ↦ by
        change (if (β 0).1 = i₀.1 ∧ (β 0).1 = im.1 then ∏ k : Fin 0, _ else 0) =
          if (β 0).1 = i₀.1 ∧ (β 0).1 = im.1 then 1 else 0
        simp)).symm
    rw [Matrix.one_apply]
    by_cases h : i₀ = im
    · subst h
      simp only [↓reduceIte, and_self]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ (hb (Fin.ext h)).elim
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · simp only [h, ↓reduceIte]
      exact (Finset.sum_eq_zero fun a _ ↦
        ite_eq_right_iff.mpr fun ha ↦ (h (Fin.ext (ha.1.symm.trans ha.2))).elim).symm
  · intro k ih i₀ im'
    rw [Fin.induction_succ, Matrix.mul_apply]
    let eSnoc :
        ((j : Fin (k.1 + 2)) → Fin (r ⟨j.1, by omega⟩)) ≃
          ((j : Fin (k.1 + 1)) → Fin (r ⟨j.1, by omega⟩)) × Fin (r k.succ) :=
      { toFun := fun β ↦ (fun j ↦ β j.castSucc, β (Fin.last (k.1 + 1)))
        invFun := fun p j ↦
          if hlt : j.1 < k.1 + 1 then p.1 ⟨j.1, hlt⟩
          else
            have hjeq : (⟨j.1, by omega⟩ : Fin (N + 1)) = k.succ :=
              Fin.ext (by simp only [Fin.val_succ]; omega)
            hjeq ▸ p.2
        left_inv := fun β ↦ by
          funext j
          by_cases hlt : j.1 < k.1 + 1
          · simp [hlt]
          · have hjeq : j = Fin.last (k.1 + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
            subst hjeq
            simp
        right_inv := fun ⟨βL, a⟩ ↦ by
          ext j
          · simp [j.isLt]
          · simp }
    calc ∑ mid : Fin (r k.castSucc),
            (Fin.induction (motive := fun j : Fin (N + 1) ↦ Matrix (Fin (r 0)) (Fin (r j)) ℝ)
              (1 : Matrix (Fin (r 0)) (Fin (r 0)) ℝ)
              (fun j acc ↦ acc * M j) k.castSucc) i₀ mid * M k mid im'
        = ∑ mid : Fin (r k.castSucc),
            (∑ βL : (j : Fin (k.1 + 1)) → Fin (r ⟨j.1, by omega⟩),
              if (βL 0).1 = i₀.1 ∧ (βL (Fin.last k.1)).1 = mid.1 then
                ∏ j : Fin k.1, M ⟨j.1, by omega⟩ (βL j.castSucc) (βL j.succ)
              else 0) * M k mid im' := by
            refine Finset.sum_congr rfl fun mid _ ↦ by
              have him := ih i₀ mid
              exact congrArg (· * M k mid im') him
      _ = ∑ βL : (j : Fin (k.1 + 1)) → Fin (r ⟨j.1, by omega⟩),
            ∑ mid : Fin (r k.castSucc),
              (if (βL 0).1 = i₀.1 ∧ (βL (Fin.last k.1)).1 = mid.1 then
                (∏ j : Fin k.1, M ⟨j.1, by omega⟩ (βL j.castSucc) (βL j.succ)) * M k mid im'
              else 0) := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun βL _ ↦ Finset.sum_congr rfl fun mid _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ βL : (j : Fin (k.1 + 1)) → Fin (r ⟨j.1, by omega⟩),
            if (βL 0).1 = i₀.1 then
              (∏ j : Fin k.1, M ⟨j.1, by omega⟩ (βL j.castSucc) (βL j.succ)) *
                M k (βL (Fin.last k.1)) im'
            else 0 := by
            refine Finset.sum_congr rfl fun βL _ ↦ ?_
            by_cases h0 : (βL 0).1 = i₀.1
            · simp only [h0, true_and, ↓reduceIte]
              refine (Finset.sum_eq_single (βL (Fin.last k.1)) ?_ ?_).trans (by simp)
              · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ (hb (Fin.ext h.symm)).elim
              · intro hmem; exact (hmem (Finset.mem_univ _)).elim
            · simp [h0]
      _ = ∑ p : ((j : Fin (k.1 + 1)) → Fin (r ⟨j.1, by omega⟩)) × Fin (r k.succ),
            if (p.1 0).1 = i₀.1 ∧ p.2.1 = im'.1 then
              (∏ j : Fin k.1, M ⟨j.1, by omega⟩ (p.1 j.castSucc) (p.1 j.succ)) *
                M k (p.1 (Fin.last k.1)) p.2
            else 0 := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun βL _ ↦ ?_
            rw [Finset.sum_eq_single im']
            · simp
            · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ (hb (Fin.ext h.2)).elim
            · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      _ = ∑ β : (j : Fin (k.1 + 2)) → Fin (r ⟨j.1, by omega⟩),
            if (β 0).1 = i₀.1 ∧ (β (Fin.last (k.1 + 1))).1 = im'.1 then
              ∏ j : Fin (k.1 + 1), M ⟨j.1, by omega⟩ (β j.castSucc) (β j.succ)
            else 0 := by
            refine (Fintype.sum_equiv eSnoc _ _ fun β ↦ ?_).symm
            have hprod :
                ∏ j : Fin (k.1 + 1), M ⟨j.1, by omega⟩ (β j.castSucc) (β j.succ) =
                  (∏ j : Fin k.1, M ⟨j.1, by omega⟩ (β j.castSucc.castSucc)
                    (β j.succ.castSucc)) *
                  M k (β (Fin.last k.1).castSucc) (β (Fin.last (k.1 + 1))) := by
              rw [Fin.prod_univ_castSucc]
              rfl
            change (if (β 0).1 = i₀.1 ∧ (β (Fin.last (k.1 + 1))).1 = im'.1 then _ else 0) =
              if (β 0).1 = i₀.1 ∧ (β (Fin.last (k.1 + 1))).1 = im'.1 then _ else 0
            rw [hprod]
            rfl

/-- Every `TTCores N p χ` with uniform bond dimension `r_unif` realizes its tensor `ttEval G` as
the exact tensor-network contraction of `ttTensorNetworkGraph N p G.rank`. -/
private lemma ttEval_eq_tnContract {N p χ : ℕ} (G : TTCores N p χ) :
    ∃ w : (ttTensorNetworkGraph N p G.rank).ParamIndex → ℝ,
      ∀ α : (ttTensorNetworkGraph N p G.rank).OpenIndex,
        (ttTensorNetworkGraph N p G.rank).contract w α =
          ttEval G (ttOpenIndexEquiv N p G.rank α) := by
  let Γ := ttTensorNetworkGraph N p G.rank
  let w : Γ.ParamIndex → ℝ := fun ⟨k, idx⟩ ↦
    let a : Fin (p + 1) := idx ⟨Sum.inl k, by simp [Γ, ttTensorNetworkGraph]⟩
    let i : Fin (G.rank k.castSucc) := idx ⟨Sum.inr k.castSucc, by simp [Γ, ttTensorNetworkGraph]⟩
    let j : Fin (G.rank k.succ) := idx ⟨Sum.inr k.succ, by simp [Γ, ttTensorNetworkGraph]⟩
    G.core k a i j
  refine ⟨w, fun α ↦ ?_⟩
  let αB : BoxIndex N p := ttOpenIndexEquiv N p G.rank α
  have h1 := prefixProd_eq_sum_paths G.rank (fun k ↦ G.core k (αB k)) (Fin.last N)
    ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩
    ⟨0, by rw [G.rank_last]; exact Nat.one_pos⟩
  have hsub0 : ∀ a : Fin (G.rank 0), a.1 = 0 := fun a ↦ by
    have hlt : a.1 < 1 := by simpa [G.rank_zero] using a.isLt
    omega
  have hsubN : ∀ a : Fin (G.rank (Fin.last N)), a.1 = 0 := fun a ↦ by
    have hlt : a.1 < 1 := by simpa [G.rank_last] using a.isLt
    omega
  have htt_eq : ttEval G αB =
      ∑ β : (j : Fin (N + 1)) → Fin (G.rank j),
        ∏ k : Fin N, G.core k (αB k) (β k.castSucc) (β k.succ) := by
    have hpref_eq : ∀ k : Fin (N + 1), ttPrefixProd G αB k =
        Fin.induction (motive := fun k : Fin (N + 1) ↦ Matrix (Fin (G.rank 0)) (Fin (G.rank k)) ℝ)
          (1 : Matrix (Fin (G.rank 0)) (Fin (G.rank 0)) ℝ)
          (fun j acc ↦ acc * G.core j (αB j)) k :=
      Fin.induction (by rw [ttPrefixProd_zero]; rfl)
        (fun k ih ↦ by rw [ttPrefixProd_succ, Fin.induction_succ, ih])
    rw [ttEval_apply, hpref_eq, h1]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hb0 : (β 0).1 = 0 := hsub0 (β 0)
    have hbN : (β (Fin.last N)).1 = 0 := hsubN (β (Fin.last N))
    simp only [Fin.val_last, hb0, hbN, and_self, ↓reduceIte]
  rw [htt_eq]
  unfold TensorNetworkGraph.contract
  refine Fintype.sum_equiv (ttInternalIndexEquiv N p G.rank) _ _ fun β ↦ ?_
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hcomb_inl : Γ.combineIndex α β (Sum.inl k) = αB k := by
    have hmem : (Sum.inl k : Fin N ⊕ Fin (N + 1)) ∈ Γ.openEdges :=
      Finset.mem_image_of_mem _ (Finset.mem_univ k)
    simp only [TensorNetworkGraph.combineIndex, hmem, ↓reduceDIte]
    rfl
  have hcomb_inr : ∀ j : Fin (N + 1),
      Γ.combineIndex α β (Sum.inr j) = ttInternalIndexEquiv N p G.rank β j := by
    intro j
    have hnmem : (Sum.inr j : Fin N ⊕ Fin (N + 1)) ∉ Γ.openEdges := by
      simp only [Γ, ttTensorNetworkGraph, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro l hl
      exact Sum.inl_ne_inr hl
    simp only [TensorNetworkGraph.combineIndex, hnmem, ↓reduceDIte]
    rfl
  dsimp only [w]
  rw [hcomb_inl, hcomb_inr, hcomb_inr]

/-- Uniformly padded TT rank vector `r_unif(0) = r_unif(N) = 1` and `r_unif(k) = χ` for
$1 \le k \le N - 1$. -/
def uniformTTRanks (N χ : ℕ) : Fin (N + 1) → ℕ :=
  fun k ↦ if k.1 = 0 ∨ k.1 = N then 1 else χ

/-- Zero-padding any `G : TTCores N p χ` to the uniform bond-dimension vector `uniformTTRanks N χ`
preserves the represented tensor `ttEval G`. -/
private lemma exists_uniformTTRanks_ttCores {N p χ : ℕ} (G : TTCores N p χ) :
    ∃ G' : TTCores N p χ, G'.rank = uniformTTRanks N χ ∧ ttEval G' = ttEval G := by
  have hle : ∀ k : Fin (N + 1), G.rank k ≤ uniformTTRanks N χ k := by
    intro k
    unfold uniformTTRanks
    by_cases h0 : k.1 = 0
    · have hk0 : k = 0 := Fin.ext h0
      subst hk0
      simp [G.rank_zero]
    · by_cases hN : k.1 = N
      · have hkN : k = Fin.last N := Fin.ext hN
        subst hkN
        simp [G.rank_last]
      · simp only [h0, hN, or_self, ite_false]
        exact G.rank_le k (Nat.pos_of_ne_zero h0) (by omega)
  let G' : TTCores N p χ :=
    { rank := uniformTTRanks N χ
      rank_zero := by simp [uniformTTRanks]
      rank_last := by simp [uniformTTRanks]
      rank_le := fun k hk0 hkN ↦ by
        have h1 : k.1 ≠ 0 := by omega
        have h2 : k.1 ≠ N := by omega
        simp [uniformTTRanks, h1, h2]
      core := fun k a i j ↦
        if hi : i.1 < G.rank k.castSucc then
          if hj : j.1 < G.rank k.succ then G.core k a ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else 0 }
  refine ⟨G', rfl, ?_⟩
  funext α
  have hpref : ∀ (k : Fin (N + 1)) (j : Fin (G'.rank k)),
      ttPrefixProd G' α k ⟨0, by rw [G'.rank_zero]; exact Nat.one_pos⟩ j =
        if hj : j.1 < G.rank k then
          ttPrefixProd G α k ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩ ⟨j.1, hj⟩
        else 0 := by
    intro k
    refine Fin.induction (motive := fun k : Fin (N + 1) ↦
      ∀ j : Fin (G'.rank k),
        ttPrefixProd G' α k ⟨0, by rw [G'.rank_zero]; exact Nat.one_pos⟩ j =
          if hj : j.1 < G.rank k then
            ttPrefixProd G α k ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩ ⟨j.1, hj⟩
          else 0) ?_ ?_ k
    · intro j
      have hj0 : j.1 = 0 := by
        have hlt : j.1 < 1 := by simpa [G'.rank_zero] using j.isLt
        omega
      have h0G : 0 < G.rank 0 := by rw [G.rank_zero]; exact Nat.one_pos
      have hjeq : j = ⟨0, by rw [G'.rank_zero]; exact Nat.one_pos⟩ := Fin.ext hj0
      rw [ttPrefixProd_zero, ttPrefixProd_zero, hjeq, Matrix.one_apply_eq]
      simp only [h0G, ↓reduceDIte, Matrix.one_apply_eq]
    · intro k ih j
      rw [ttPrefixProd_succ, Matrix.mul_apply]
      by_cases hj : j.1 < G.rank k.succ
      · simp only [hj, ↓reduceDIte, ttPrefixProd_succ, Matrix.mul_apply]
        have hstep :
            ∑ l : Fin (G'.rank k.castSucc),
              ttPrefixProd G' α k.castSucc ⟨0, by rw [G'.rank_zero]; exact Nat.one_pos⟩ l *
                G'.core k (α k) l j =
            ∑ l : Fin (G'.rank k.castSucc),
              if hl : l.1 < G.rank k.castSucc then
                ttPrefixProd G α k.castSucc ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩ ⟨l.1, hl⟩ *
                  G.core k (α k) ⟨l.1, hl⟩ ⟨j.1, hj⟩
              else 0 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [ih l]
          by_cases hl : l.1 < G.rank k.castSucc
          · simp [G', hl, hj]
          · simp [G', hl]
        rw [hstep]
        have hle_k : G.rank k.castSucc ≤ G'.rank k.castSucc := hle k.castSucc
        let emb : Fin (G.rank k.castSucc) ↪ Fin (G'.rank k.castSucc) :=
          ⟨Fin.castLE hle_k, Fin.castLE_injective hle_k⟩
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
        · rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp [emb, l.isLt]
        · intro l _ hl_not
          have hnot : ¬ l.1 < G.rank k.castSucc := by
            intro hlt
            apply hl_not
            exact Finset.mem_map.mpr ⟨⟨l.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simp only [hnot, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hc0 : G'.core k (α k) l j = 0 := by
          by_cases hl : l.1 < G.rank k.castSucc <;> simp [G', hl, hj]
        rw [hc0, mul_zero]
  have hlast := hpref (Fin.last N) ⟨0, by rw [G'.rank_last]; exact Nat.one_pos⟩
  have h0N : 0 < G.rank (Fin.last N) := by rw [G.rank_last]; exact Nat.one_pos
  rw [ttEval_apply, ttEval_apply]
  simpa [h0N] using hlast

/-- **Corollary `cor:tt_pdim` (unconstrained TT regression class)**:
For order-$N$ tensor trains with mode size $m = p + 1$ and bond dimensions `r`,
$\mathrm{Pdim}(\mathcal{H}_{\mathrm{TT}}^{\mathrm{regression}}) \le 2 N_G \ln(12 N)$
where $N_G = \sum_{k=1}^N (p + 1) r_{k-1} r_k$. -/
theorem pdim_ttUnconstrainedClass_le {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ)
    (r : Fin (N + 1) → ℕ) :
    HasFinitePseudoDim (ttUnconstrainedClass x₀ rPatch p r) ∧
      (pseudoDim (ttUnconstrainedClass x₀ rPatch p r) : ℝ) ≤
        2 * (ttParamCount N p r : ℝ) * Real.log (12 * (N : ℝ)) := by
  refine ⟨hasFinitePseudoDim_tnRegression _ _, ?_⟩
  have h := pdim_tnRegression_le (ttTensorNetworkGraph N p r) (ttPatchFeatureMap x₀ rPatch p r)
  rwa [ttTensorNetworkGraph_numParams, Fintype.card_fin] at h

/-- The constrained TT hypothesis class $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$ is a subset
of the unconstrained uniform-rank-$\chi$ TT regression class. -/
theorem ttHypClass_subset_ttUnconstrainedClass {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ)
    (Λ : ℝ) (χ : ℕ) :
    ttHypClass x₀ rPatch p Λ χ ⊆
      ttUnconstrainedClass x₀ rPatch p (uniformTTRanks N χ) := by
  intro h hh
  obtain ⟨A, hA_mem, rfl⟩ := mem_ttHypClass.mp hh
  obtain ⟨G, rfl⟩ := hasTTRankLe_iff.mp (mem_ttTensorClass.mp hA_mem).1
  obtain ⟨G', hG'_rank, hG'_eq⟩ := exists_uniformTTRanks_ttCores G
  obtain ⟨w, hw⟩ := ttEval_eq_tnContract G'
  have hA_eq : ttEval G = ttEval G' := hG'_eq.symm
  rw [hA_eq]
  -- Transport `w` along `hG'_rank : G'.rank = uniformTTRanks N χ`
  have hmem : ttPredictor x₀ rPatch (ttEval G') ∈
      ttUnconstrainedClass x₀ rPatch p G'.rank := by
    refine ⟨w, ?_⟩
    funext x
    rw [ttPredictor_eq_frobInner, frobInner_eq_sum]
    unfold TensorNetworkGraph.regressionEval ttPatchFeatureMap
    refine (Fintype.sum_equiv (ttOpenIndexEquiv N p G'.rank) _ _ fun α ↦ ?_).symm
    rw [hw α]
  rwa [hG'_rank] at hmem

/-- **Corollary `cor:tt_pdim` (constrained TT hypothesis class)**:
For $\chi \ge 1$, the constrained TT hypothesis class $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$
has finite pseudo-dimension satisfying
$\mathrm{Pdim}(\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)) \le
2 N (p + 1) \chi^2 \ln(12 N)$. -/
theorem pdim_ttHypClass_le {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ) (Λ : ℝ) {χ : ℕ}
    (hχ : 1 ≤ χ) :
    HasFinitePseudoDim (ttHypClass x₀ rPatch p Λ χ) ∧
      (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℝ) ≤
        2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ)) := by
  have hsub := ttHypClass_subset_ttUnconstrainedClass x₀ rPatch p Λ χ
  obtain ⟨hfin_un, hbound_un⟩ := pdim_ttUnconstrainedClass_le x₀ rPatch p (uniformTTRanks N χ)
  have hfin : HasFinitePseudoDim (ttHypClass x₀ rPatch p Λ χ) :=
    hasFinitePseudoDim_mono hsub hfin_un
  refine ⟨hfin, ?_⟩
  have hmono : (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℝ) ≤
      (pseudoDim (ttUnconstrainedClass x₀ rPatch p (uniformTTRanks N χ)) : ℝ) :=
    Nat.cast_le.mpr (pseudoDim_mono hsub hfin_un)
  have hparam_le : ttParamCount N p (uniformTTRanks N χ) ≤ N * (p + 1) * χ ^ 2 := by
    unfold ttParamCount
    have hterm : ∀ k : Fin N,
        (p + 1) * uniformTTRanks N χ k.castSucc * uniformTTRanks N χ k.succ ≤ (p + 1) * χ ^ 2 := by
      intro k
      have hr1 : uniformTTRanks N χ k.castSucc ≤ χ := by
        unfold uniformTTRanks; split_ifs <;> omega
      have hr2 : uniformTTRanks N χ k.succ ≤ χ := by
        unfold uniformTTRanks; split_ifs <;> omega
      calc (p + 1) * uniformTTRanks N χ k.castSucc * uniformTTRanks N χ k.succ
          ≤ (p + 1) * χ * χ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left (p + 1) hr1) hr2
        _ = (p + 1) * χ ^ 2 := by ring
    calc ∑ k : Fin N, (p + 1) * uniformTTRanks N χ k.castSucc * uniformTTRanks N χ k.succ
        ≤ ∑ _k : Fin N, (p + 1) * χ ^ 2 := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = N * ((p + 1) * χ ^ 2) := by simp
      _ = N * (p + 1) * χ ^ 2 := by ring
  have hlog_nn : 0 ≤ Real.log (12 * (N : ℝ)) := by
    by_cases hN0 : N = 0
    · simp [hN0]
    · have hN1 : (1 : ℝ) ≤ 12 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
        linarith
      exact Real.log_nonneg hN1
  have hparam_leR : (ttParamCount N p (uniformTTRanks N χ) : ℝ) ≤
      (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 := by
    exact_mod_cast hparam_le
  calc (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℝ)
      ≤ 2 * (ttParamCount N p (uniformTTRanks N χ) : ℝ) * Real.log (12 * (N : ℝ)) :=
        hmono.trans hbound_un
    _ ≤ 2 * ((N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2) * Real.log (12 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hparam_leR (by norm_num)) hlog_nn
    _ = 2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ)) := by ring

/-- **Remark 7.1 (Explicit TT squared-loss pseudo-dimension bound)**:
Combining Lemma `lem:loss_pdim_sq` (`pdim_sqLoss_le`) with Corollary `cor:tt_pdim`
(`pdim_ttHypClass_le`) gives for $\chi \ge 1$:
$\mathrm{Pdim}(\mathcal{G}) \le 4(2 \cdot 2 N (p+1) \chi^2 \ln(12 N) + 1)\log_2(6)$. -/
theorem pdim_sqLoss_ttHypClass_le {N : ℕ} (x₀ : Fin N → ℝ) (rPatch : ℝ) (p : ℕ) (Λ : ℝ) {χ : ℕ}
    (hχ : 1 ≤ χ) :
    HasFinitePseudoDim (sqLossClass (ttHypClass x₀ rPatch p Λ χ)) ∧
      (pseudoDim (sqLossClass (ttHypClass x₀ rPatch p Λ χ)) : ℝ) ≤
        4 * (2 * (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℝ) + 1) * Real.logb 2 6 ∧
      (pseudoDim (sqLossClass (ttHypClass x₀ rPatch p Λ χ)) : ℝ) ≤
        4 * (2 * (2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ))) + 1) *
          Real.logb 2 6 := by
  obtain ⟨hfinH, hboundH⟩ := pdim_ttHypClass_le x₀ rPatch p Λ hχ
  have heH : epseudoDim (ttHypClass x₀ rPatch p Λ χ) ≤
      (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℕ∞) :=
    (natCast_pseudoDim hfinH).symm.le
  obtain ⟨hfinG, hboundG⟩ := pdim_sqLoss_le heH
  refine ⟨hfinG, hboundG, ?_⟩
  have hlog26_nn : 0 ≤ Real.logb 2 6 := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
  refine hboundG.trans ?_
  have hinner :
      4 * (2 * (pseudoDim (ttHypClass x₀ rPatch p Λ χ) : ℝ) + 1) ≤
        4 * (2 * (2 * (N : ℝ) * ((p + 1 : ℕ) : ℝ) * (χ : ℝ) ^ 2 * Real.log (12 * (N : ℝ))) +
          1) := by
    linarith
  exact mul_le_mul_of_nonneg_right hinner hlog26_nn

end Papers.arxiv_2604_25631
