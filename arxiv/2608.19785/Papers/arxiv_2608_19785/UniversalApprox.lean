module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Murari, Erik Jansson, Chris Budd OBE,
   and Carola-Bibiane Schönlieb, "Learning piecewise-smooth dynamical systems", arXiv:2608.19785,
   https://arxiv.org/abs/2608.19785. Original paper copyright (c) 2026 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.UniversalApprox
public import Papers.arxiv_2608_19785.Benchmarks
public import Papers.arxiv_2608_19785.GeometryPreservingNetwork

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Exact ReLU Gating, Universal Approximation, and Intended-Domain Witnesses

Formalizes Theorem `thm:reluGating`, Definition and Theorem `thm:approx-piecewise-smooth`, the
exact piecewise-affine representation remark (proved on all of `Ω × ℝ` under `IsPartitionCover`),
the Benchmark A binary switching code of Section 5.3, and concrete Benchmark A / PP04
approximation witnesses from Davide Murari, Erik Jansson, Chris Budd OBE, and Carola-Bibiane
Schönlieb, *Learning piecewise-smooth dynamical systems* (`arXiv:2608.19785`, dated `2026-08-20`).

## Main declarations

- **ReLU gating and universal approximation**:
  `Papers.arxiv_2608_19785.exists_ann_relu_gating`,
  `Papers.arxiv_2608_19785.IsPiecewiseSmoothOn`,
  `Papers.arxiv_2608_19785.exists_geomPreserving_approx`,
  `Papers.arxiv_2608_19785.exists_geomPreserving_piecewiseAffine`,
  `Papers.arxiv_2608_19785.exists_geomPreserving_piecewiseAffine_off_switchingSet`.
- **Benchmark A binary code and intended-domain witnesses**:
  `Papers.arxiv_2608_19785.benchmarkASwitchingMatrix`,
  `Papers.arxiv_2608_19785.benchmarkASwitchingCode`,
  `Papers.arxiv_2608_19785.benchmarkASwitchingCode_realizable`,
  `Papers.arxiv_2608_19785.benchmarkASwitchingCode_eq`,
  `Papers.arxiv_2608_19785.benchmarkA_approx_witness`,
  `Papers.arxiv_2608_19785.benchmarkA_piecewiseAffine_witness`,
  `Papers.arxiv_2608_19785.pp04_approx_witness`.

## Source correspondence

From `arXiv:2608.19785` (`arXiv:2608.19785`, dated `2026-08-20`):
- `\label{thm:reluGating}` (`mainArxiv.tex:724-754`): `exists_ann_relu_gating`.
- Piecewise-smooth definition & `\label{thm:approx-piecewise-smooth}` (`mainArxiv.tex:758-824`):
  `IsPiecewiseSmoothOn`, `exists_geomPreserving_approx`.
- Piecewise-affine exact representation remark (`mainArxiv.tex:826-832`):
  `exists_geomPreserving_piecewiseAffine` (exact on all of `Ω × ℝ` under `IsPartitionCover`, via
  `exactCellIndicatorANN`) and `exists_geomPreserving_piecewiseAffine_off_switchingSet`.
- Section 5.3 Benchmark A switching code (`mainArxiv.tex:1166-1179`): `benchmarkASwitchingCode`,
  `benchmarkASwitchingCode_realizable`, `benchmarkASwitchingCode_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_19785

open Filter MeasureTheory NeuralNetwork Set
open scoped Topology

/-! ### 1. Exact ReLU Gating and Universal Approximation -/

section GatingAndApprox

private lemma append_apply_lt {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) {k : ℕ}
    (hk : k < m) :
    Fin.append u v ⟨k, by omega⟩ = u ⟨k, hk⟩ := by
  change Fin.append u v (Fin.castAdd n ⟨k, hk⟩) = u ⟨k, hk⟩
  exact Fin.append_left u v ⟨k, hk⟩

private lemma append_apply_ge {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) {k : ℕ}
    (hge : m ≤ k) (hlt : k < m + n) :
    Fin.append u v ⟨k, hlt⟩ = v ⟨k - m, by omega⟩ := by
  have hcast : (⟨k, hlt⟩ : Fin (m + n)) = Fin.natAdd m ⟨k - m, by omega⟩ := by
    ext; simp [Fin.natAdd]; omega
  rw [hcast]
  exact Fin.append_right u v ⟨k - m, by omega⟩

private lemma continuous_append {α : Type*} [TopologicalSpace α] {m n : ℕ}
    {f : α → Fin m → ℝ} {g : α → Fin n → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ Fin.append (f x) (g x)) := by
  refine continuous_pi fun i ↦ Fin.addCases (m := m) (n := n) (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left]; exact (continuous_apply j).comp hf
  · simp only [Fin.append_right]; exact (continuous_apply j).comp hg

private lemma realizeAt_parallel₂Relu_eq (Φ₁ Φ₂ : ANN) {m₁ m₂ n₁ n₂ : ℕ}
    (hin₁ : Φ₁.inDim = m₁) (hin₂ : Φ₂.inDim = m₂)
    (hout₁ : Φ₁.outDim = n₁) (hout₂ : Φ₂.outDim = n₂)
    (x₁ : Fin m₁ → ℝ) (x₂ : Fin m₂ → ℝ) :
    (Φ₁.parallel₂Relu Φ₂).realizeAt relu
        ((ANN.inDim_parallel₂Relu Φ₁ Φ₂).trans (congrArg₂ (· + ·) hin₁ hin₂))
        ((ANN.outDim_parallel₂Relu Φ₁ Φ₂).trans (congrArg₂ (· + ·) hout₁ hout₂))
        (Fin.append x₁ x₂) =
      Fin.append (Φ₁.realizeAt relu hin₁ hout₁ x₁) (Φ₂.realizeAt relu hin₂ hout₂ x₂) := by
  subst hin₁; subst hin₂; subst hout₁; subst hout₂
  change (Φ₁.parallel₂Relu Φ₂).realize relu (Fin.append x₁ x₂) =
    Fin.append (Φ₁.realize relu x₁) (Φ₂.realize relu x₂)
  exact ANN.realize_parallel₂Relu Φ₁ Φ₂ x₁ x₂

/-- **Exact ReLU gating on compact sets** (`thm:reluGating`, `mainArxiv.tex:724-754`):
for any compact `Ω ⊂ ℝ^d`, `T : ℝ`, and `R ∈ F_{ReLU}^{d+1, m}`, there exists
`Rtilde ∈ F_{ReLU}^{d+2, m}` matching `R(x, t)` at `s = 1` and `0` at `s = 0` on
`Ω × [0, T] × {0, 1}`. -/
theorem exists_ann_relu_gating {d m : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω) (T : ℝ)
    (R : ANN) (hinR : R.inDim = d + 1) (houtR : R.outDim = m) :
    ∃ (Rtilde : ANN) (hin : Rtilde.inDim = d + 2) (hout : Rtilde.outDim = m),
      ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ s : ℝ, s = 0 ∨ s = 1 →
        Rtilde.realizeAt relu hin hout
            (Fin.append (Fin.append x ![t]) ![s] : Fin (d + 1 + 1) → ℝ) =
          if s = 1 then R.realizeAt relu hinR houtR (Fin.append x ![t]) else 0 := by
  classical
  let extXT : (Fin d → ℝ) × ℝ → Fin (d + 1) → ℝ := fun p ↦ Fin.append p.1 ![p.2]
  have hcont_ext : Continuous extXT :=
    continuous_append continuous_fst (continuous_pi fun i ↦ by fin_cases i; exact continuous_snd)
  let Kxt : Set (Fin (d + 1) → ℝ) := extXT '' (Ω ×ˢ Set.Icc (0 : ℝ) T)
  have hKxt : IsCompact Kxt := (hΩ.prod isCompact_Icc).image hcont_ext
  let normR : (Fin (d + 1) → ℝ) → ℝ := fun z ↦ ‖R.realizeAt relu hinR houtR z‖
  have hcont_norm : Continuous normR := (R.continuous_realizeAt continuous_relu hinR houtR).norm
  let lam : ℝ := if Kxt.Nonempty then sSup (normR '' Kxt) else 0
  have hbound : ∀ x ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      ‖R.realizeAt relu hinR houtR (Fin.append x ![t])‖ ≤ lam := by
    intro x hx t ht
    have hmem : extXT (x, t) ∈ Kxt := ⟨(x, t), ⟨hx, ht⟩, rfl⟩
    have hne : Kxt.Nonempty := ⟨_, hmem⟩
    dsimp only [lam]
    simp only [hne, ↓reduceIte]
    exact le_csSup (hKxt.image hcont_norm).bddAbove (Set.mem_image_of_mem normR hmem)
  let P : ANN := R.parallel₂Relu (ANN.idRelu 1)
  have hinP : P.inDim = d + 1 + 1 :=
    (ANN.inDim_parallel₂Relu R (ANN.idRelu 1)).trans (congrArg₂ (· + ·) hinR (ANN.inDim_idRelu 1))
  have houtP : P.outDim = m + 1 :=
    (ANN.outDim_parallel₂Relu R (ANN.idRelu 1)).trans
      (congrArg₂ (· + ·) houtR (ANN.outDim_idRelu 1))
  let Wpre : Matrix (Fin (m + m)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦
    Fin.addCases
      (fun r₁ ↦ Fin.addCases (fun c₁ ↦ if r₁.val = c₁.val then 1 else 0) (fun _ ↦ lam) j)
      (fun r₂ ↦ Fin.addCases (fun c₁ ↦ if r₂.val = c₁.val then -1 else 0) (fun _ ↦ lam) j)
      i
  let Bpre : Fin (m + m) → ℝ := fun _ ↦ -lam
  let Wout : Matrix (Fin m) (Fin (m + m)) ℝ := Matrix.of fun i j ↦
    Fin.addCases (fun j₁ ↦ if i = j₁ then 1 else 0) (fun j₂ ↦ if i = j₂ then -1 else 0) j
  let Lpre : AffineLayer (m + 1) (m + m) := ⟨Wpre, Bpre⟩
  let Lout : AffineLayer (m + m) m := ⟨Wout, 0⟩
  let head : ANN := ANN.mk (m + 1) m (ANNChain.cons Lpre (ANNChain.single Lout))
  have hin_head : head.inDim = m + 1 := rfl
  have hout_head : head.outDim = m := rfl
  have hR_comp : head.inDim = P.outDim := hin_head.trans houtP.symm
  let Rtilde : ANN := head.comp P hR_comp
  have hinRtilde : Rtilde.inDim = d + 2 := (ANN.inDim_comp _ _ _).trans hinP
  have houtRtilde : Rtilde.outDim = m := rfl
  refine ⟨Rtilde, hinRtilde, houtRtilde, fun x hx t ht s hs ↦ ?_⟩
  have hP : P.realizeAt relu hinP houtP
        (Fin.append (Fin.append x ![t]) ![s] : Fin (d + 1 + 1) → ℝ) =
      Fin.append (R.realizeAt relu hinR houtR (Fin.append x ![t])) ![s] := by
    rw [realizeAt_parallel₂Relu_eq R (ANN.idRelu 1) hinR (ANN.inDim_idRelu 1) houtR
      (ANN.outDim_idRelu 1) (Fin.append x ![t]) ![s]]
    congr 1
    change (ANN.idRelu 1).realize relu ![s] = ![s]
    exact ANN.realize_idRelu 1 ![s]
  have hhead : ∀ (r : Fin m → ℝ),
      head.realizeAt relu hin_head hout_head (Fin.append r ![s]) = fun j : Fin m ↦
        relu (r j - lam * (1 - s)) - relu (-r j - lam * (1 - s)) := by
    intro r
    change (ANN.mk (m + 1) m (ANNChain.cons Lpre (ANNChain.single Lout))).realize relu
      (Fin.append r ![s]) = _
    rw [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single]
    change Wout.mulVec (multidimAct relu (Wpre.mulVec (Fin.append r ![s]) + Bpre)) + 0 = _
    have hact : multidimAct relu (Wpre.mulVec (Fin.append r ![s]) + Bpre) =
        fun k ↦ relu (Wpre.mulVec (Fin.append r ![s]) k - lam) := by
      ext k
      simp only [multidimAct_apply, Pi.add_apply, Bpre, sub_eq_add_neg]
    have hWout : ∀ v : Fin (m + m) → ℝ,
        Wout.mulVec v = fun j ↦ ∑ i : Fin (m + m), Wout j i * v i := fun _ ↦ rfl
    rw [hact, add_zero, hWout]
    ext j
    rw [Fin.sum_univ_add]
    simp only [Wout, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right]
    have htop : (∑ j₁ : Fin m, (if j = j₁ then (1 : ℝ) else 0) *
        relu (Wpre.mulVec (Fin.append r ![s]) (Fin.castAdd m j₁) - lam)) =
        relu (r j - lam * (1 - s)) := by
      have hterm : (Wpre.mulVec (Fin.append r ![s])) (Fin.castAdd m j) = r j + lam * s := by
        simp only [Matrix.mulVec, dotProduct, Wpre, Matrix.of_apply, Fin.addCases_left,
          Fin.sum_univ_add, Fin.addCases_right]
        have hr1 : (∑ c₁ : Fin m,
            (if j.val = c₁.val then (1 : ℝ) else 0) * Fin.append r ![s] (Fin.castAdd 1 c₁)) =
            r j := by
          calc ∑ c₁ : Fin m,
                (if j.val = c₁.val then (1 : ℝ) else 0) * Fin.append r ![s] (Fin.castAdd 1 c₁)
              = ∑ c₁ : Fin m, (if j = c₁ then 1 else 0) * r c₁ := by
                refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
                rw [Fin.append_left]
                congr 1; congr 1
                exact propext ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
            _ = r j := by simp
        have hs1 : (∑ x_1 : Fin 1, lam * Fin.append r ![s] (Fin.natAdd m x_1)) = lam * s := by
          simp [Fin.append_right]
        rw [hr1, hs1]
      have hsingle : (∑ j₁ : Fin m, (if j = j₁ then (1 : ℝ) else 0) *
          relu (Wpre.mulVec (Fin.append r ![s]) (Fin.castAdd m j₁) - lam)) =
          relu (Wpre.mulVec (Fin.append r ![s]) (Fin.castAdd m j) - lam) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hsingle, hterm]
      ring_nf
    have hbot : (∑ j₂ : Fin m, (if j = j₂ then (-1 : ℝ) else 0) *
        relu (Wpre.mulVec (Fin.append r ![s]) (Fin.natAdd m j₂) - lam)) =
        -relu (-r j - lam * (1 - s)) := by
      have hterm : (Wpre.mulVec (Fin.append r ![s])) (Fin.natAdd m j) = -r j + lam * s := by
        simp only [Matrix.mulVec, dotProduct, Wpre, Matrix.of_apply, Fin.addCases_right,
          Fin.sum_univ_add, Fin.addCases_left]
        have hr2 : (∑ c₁ : Fin m,
            (if j.val = c₁.val then (-1 : ℝ) else 0) * Fin.append r ![s] (Fin.castAdd 1 c₁)) =
            -r j := by
          calc ∑ c₁ : Fin m,
                (if j.val = c₁.val then (-1 : ℝ) else 0) * Fin.append r ![s] (Fin.castAdd 1 c₁)
              = ∑ c₁ : Fin m, (if j = c₁ then -1 else 0) * r c₁ := by
                refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
                rw [Fin.append_left]
                congr 1; congr 1
                exact propext ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
            _ = -r j := by simp
        have hs2 : (∑ x_1 : Fin 1, lam * Fin.append r ![s] (Fin.natAdd m x_1)) = lam * s := by
          simp [Fin.append_right]
        rw [hr2, hs2]
      have hsingle : (∑ j₂ : Fin m, (if j = j₂ then (-1 : ℝ) else 0) *
          relu (Wpre.mulVec (Fin.append r ![s]) (Fin.natAdd m j₂) - lam)) =
          -relu (Wpre.mulVec (Fin.append r ![s]) (Fin.natAdd m j) - lam) := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hbj; simp [hbj.symm]
        · intro hj; exact False.elim (hj (Finset.mem_univ j))
      rw [hsingle, hterm]
      ring_nf
    rw [htop, hbot]
    ring
  dsimp only [Rtilde]
  rw [ANN.realizeAt_comp head P hR_comp relu hinP houtP hin_head hout_head, hP, hhead]
  set rx := R.realizeAt relu hinR houtR (Fin.append x ![t])
  rcases hs with rfl | rfl
  · simp only [zero_ne_one, ↓reduceIte, sub_zero, mul_one]
    ext j
    have hnorm_j : |rx j| ≤ lam := (norm_le_pi_norm rx j).trans (hbound x hx t ht)
    have h1 : rx j - lam ≤ 0 := by linarith [(abs_le.mp hnorm_j).2]
    have h2 : -rx j - lam ≤ 0 := by linarith [(abs_le.mp hnorm_j).1]
    rw [relu_eq_zero_of_nonpos h1, relu_eq_zero_of_nonpos h2, sub_self, Pi.zero_apply]
  · simp only [↓reduceIte, sub_self, mul_zero, sub_zero]
    ext j
    exact relu_sub_relu_neg _

/-- Piecewise-smooth vector field on a compact set `Ω` with respect to a polyhedral partition `P`
(`mainArxiv.tex:758-768`): each cell `k` has an extension `FExt k : (Fin d → ℝ) × ℝ → Fin d → ℝ`
continuous on `closure (Ω ∩ P_k) × ℝ`, smooth on `(Ω ∩ P_k) × ℝ`, and agreeing with `F` on
`(Ω ∩ P_k) × ℝ`. -/
def IsPiecewiseSmoothOn {d K : ℕ} (Ω : Set (Fin d → ℝ)) (P : PolyhedralPartition d K)
    (F : (Fin d → ℝ) → ℝ → (Fin d → ℝ))
    (FExt : Fin K → (Fin d → ℝ) × ℝ → (Fin d → ℝ)) : Prop :=
  (∀ k : Fin K, ContinuousOn (FExt k) (closure (Ω ∩ (P.cells k).region) ×ˢ Set.univ)) ∧
    (∀ k : Fin K, ContDiffOn ℝ ⊤ (FExt k) ((Ω ∩ (P.cells k).region) ×ˢ Set.univ)) ∧
    (∀ k : Fin K, ∀ x ∈ Ω ∩ (P.cells k).region, ∀ t : ℝ, F x t = FExt k (x, t))

/-- **Approximation of piecewise-smooth systems without creating new jumps**
(`thm:approx-piecewise-smooth`, `mainArxiv.tex:769-824`): for any compact `Ω`, `T : ℝ`, disjoint
partition `P` covering `Ω \ Γ_P`, and `ε > 0`, there exists `N ∈ F_P^d` with
`sup_{(x,t) ∈ (Ω \ Γ_P) × [0,T]} ‖F(x,t) - N(x,t)‖_∞ < ε`. -/
theorem exists_geomPreserving_approx {d K : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω) (T : ℝ)
    {P : PolyhedralPartition d K}
    (hdisj : Pairwise (fun i j ↦ Disjoint (P.cells i).region (P.cells j).region))
    (hcover : Ω \ switchingSet P = ⋃ k : Fin K, Ω ∩ (P.cells k).region)
    {F : (Fin d → ℝ) → ℝ → (Fin d → ℝ)} {FExt : Fin K → (Fin d → ℝ) × ℝ → (Fin d → ℝ)}
    (hF : IsPiecewiseSmoothOn Ω P F FExt) {ε : ℝ} (hε : 0 < ε) :
    ∃ N ∈ geomPreservingSubmodule P,
      (∀ x ∈ Ω \ switchingSet P, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F x t - N (x, t)‖ < ε / 2) ∧
        sSup ((fun p : (Fin d → ℝ) × ℝ ↦ ‖F p.1 p.2 - N p‖) ''
          ((Ω \ switchingSet P) ×ˢ Set.Icc (0 : ℝ) T)) < ε := by
  classical
  have hterm : ∀ k : Fin K, ∃ Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ),
      IsGeomPreserving P Nk ∧
      (∀ x ∈ Ω ∩ (P.cells k).region, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖FExt k (x, t) - Nk (x, t)‖ < ε / 2) ∧
      (∀ x ∈ Ω \ switchingSet P, ∀ t ∈ Set.Icc (0 : ℝ) T,
        x ∉ (P.cells k).region → Nk (x, t) = 0) := by
    intro k
    let S_k : Set (Fin d → ℝ) := closure (Ω ∩ (P.cells k).region)
    have hS_k : IsCompact S_k := hΩ.of_isClosed_subset isClosed_closure
      (closure_minimal Set.inter_subset_left hΩ.isClosed)
    let K_k : Set (Fin (d + 1) → ℝ) :=
      (fun p : (Fin d → ℝ) × ℝ ↦ Fin.append p.1 ![p.2]) '' (S_k ×ˢ Set.Icc (0 : ℝ) T)
    have hpack : Continuous (fun p : (Fin d → ℝ) × ℝ ↦ Fin.append p.1 ![p.2]) :=
      continuous_append continuous_fst (continuous_pi fun i ↦ by fin_cases i; exact continuous_snd)
    have hK_k : IsCompact K_k := (hS_k.prod isCompact_Icc).image hpack
    let g_k : (Fin (d + 1) → ℝ) → Fin d → ℝ :=
      fun z ↦ FExt k (fun j ↦ z (Fin.castAdd 1 j), z (Fin.natAdd d 0))
    have hg_cont : ContinuousOn g_k K_k := by
      let unpack : (Fin (d + 1) → ℝ) → (Fin d → ℝ) × ℝ :=
        fun z ↦ (fun j ↦ z (Fin.castAdd 1 j), z (Fin.natAdd d 0))
      have hunpack : Continuous unpack :=
        (continuous_pi fun j ↦ continuous_apply (Fin.castAdd 1 j)).prodMk
          (continuous_apply (Fin.natAdd d 0))
      refine (hF.1 k).comp hunpack.continuousOn fun z hz ↦ ?_
      rcases hz with ⟨⟨x, t⟩, ⟨hx, _ht⟩, rfl⟩
      refine ⟨?_, Set.mem_univ _⟩
      convert hx using 1
      ext j
      simp [Fin.append_left]
    obtain ⟨Psik, hinPsik, houtPsik, _hlen, happrox_k⟩ :=
      exists_ann_relu_approx_compact_vec hK_k hg_cont (half_pos hε)
    obtain ⟨Psik_g, hinG, houtG, hgate⟩ :=
      exists_ann_relu_gating hΩ T Psik hinPsik houtPsik
    let Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ) := fun p ↦
      Psik_g.realizeAt relu hinG houtG
        (Fin.append (Fin.append p.1 ![p.2])
          ((cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
            (outDim_cellIndicatorANN P k) (switchingCode P p.1)) : Fin (d + 1 + 1) → ℝ)
    refine ⟨Nk, ⟨1, cellIndicatorANN P k, Psik_g, rfl, rfl, hinG, houtG, fun _ _ ↦ rfl⟩,
      fun x hx t ht ↦ ?_, fun x hx t ht hxnot ↦ ?_⟩
    · have hxnotGamma : x ∉ switchingSet P := by
        have hxmem : x ∈ Ω \ switchingSet P := hcover ▸ Set.mem_iUnion.mpr ⟨k, hx⟩
        exact hxmem.2
      have hind0 : (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
          (outDim_cellIndicatorANN P k) (switchingCode P x) 0 = 1 := by
        rw [realize_cellIndicatorANN_switchingCode P k hxnotGamma, Set.indicator_apply]
        simp only [hx.2, ↓reduceIte]
      have hind : (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
          (outDim_cellIndicatorANN P k) (switchingCode P x) = ![1] := by
        ext i; fin_cases i; exact hind0
      have hgate_x : Nk (x, t) = Psik.realizeAt relu hinPsik houtPsik (Fin.append x ![t]) := by
        dsimp only [Nk]
        rw [hind]
        have hg1 := hgate x hx.1 t ht 1 (Or.inr rfl)
        simp only [↓reduceIte] at hg1
        exact hg1
      rw [hgate_x, norm_sub_rev]
      have hmem_K : Fin.append x ![t] ∈ K_k :=
        ⟨(x, t), ⟨subset_closure hx, ht⟩, rfl⟩
      have heq_g : g_k (Fin.append x ![t]) = FExt k (x, t) := by
        dsimp only [g_k]
        congr 1
        refine Prod.ext (funext fun j ↦ Fin.append_left x ![t] j) ?_
        simp [Fin.append_right]
      simpa [heq_g] using happrox_k (Fin.append x ![t]) hmem_K
    · have hind0 : (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
          (outDim_cellIndicatorANN P k) (switchingCode P x) 0 = 0 := by
        rw [realize_cellIndicatorANN_switchingCode P k hx.2, Set.indicator_apply]
        simp only [hxnot, ↓reduceIte]
      have hind : (cellIndicatorANN P k).realizeAt (inDim_cellIndicatorANN P k)
          (outDim_cellIndicatorANN P k) (switchingCode P x) = ![0] := by
        ext i; fin_cases i; exact hind0
      dsimp only [Nk]
      rw [hind]
      have hg0 := hgate x hx.1 t ht 0 (Or.inl rfl)
      simp only [zero_ne_one, ↓reduceIte] at hg0
      exact hg0
  choose N_k hGP_k happrox_k hzero_k using hterm
  let N : (Fin d → ℝ) × ℝ → (Fin d → ℝ) := ∑ k : Fin K, N_k k
  have hN_mem : N ∈ geomPreservingSubmodule P :=
    Submodule.sum_mem (geomPreservingSubmodule P) fun k _ ↦
      (mem_geomPreservingSubmodule_iff P).mpr (hGP_k k)
  have hpt : ∀ x ∈ Ω \ switchingSet P, ∀ t ∈ Set.Icc (0 : ℝ) T, ‖F x t - N (x, t)‖ < ε / 2 := by
    intro x hx t ht
    have hx_union : x ∈ ⋃ k : Fin K, Ω ∩ (P.cells k).region := hcover ▸ hx
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hx_union
    have hsum_eq : N (x, t) = N_k k₀ (x, t) := by
      dsimp only [N]
      rw [Finset.sum_apply, Finset.sum_eq_single k₀]
      · intro j _ hjk
        have hj_not : x ∉ (P.cells j).region := fun hj ↦
          Set.disjoint_left.mp (hdisj hjk) hj hk₀.2
        exact hzero_k j x hx t ht hj_not
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ k₀))
    rw [hsum_eq, hF.2.2 k₀ x hk₀ t]
    exact happrox_k k₀ x hk₀ t ht
  refine ⟨N, hN_mem, hpt, ?_⟩
  let S_err : Set ℝ :=
    (fun p : (Fin d → ℝ) × ℝ ↦ ‖F p.1 p.2 - N p‖) ''
      ((Ω \ switchingSet P) ×ˢ Set.Icc (0 : ℝ) T)
  rcases Set.eq_empty_or_nonempty S_err with hemp | hne
  · change sSup S_err < ε
    rw [hemp, Real.sSup_empty]
    exact hε
  · have hle : sSup S_err ≤ ε / 2 := by
      refine csSup_le hne ?_
      rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact (hpt x hx t ht).le
    linarith

private lemma exists_gated_affine_from_indicator {d K : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω)
    (P : PolyhedralPartition d K) (k : Fin K)
    (W : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ)
    (indNet : JumpANN) (hinI : indNet.inDim = totalDim P) (houtI : indNet.outDim = 1)
    {S : Set (Fin d → ℝ)}
    (hind : ∀ x ∈ S, indNet.realizeAt hinI houtI (switchingCode P x) 0 =
      (P.cells k).region.indicator (fun _ ↦ (1 : ℝ)) x) :
    ∃ Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ),
      IsGeomPreserving P Nk ∧
      ∀ x ∈ Ω ∩ S, ∀ t : ℝ,
        Nk (x, t) = (P.cells k).region.indicator (fun y ↦ W.mulVec y + w) x := by
  let Waug : Matrix (Fin d) (Fin (d + 1)) ℝ :=
    Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ W i j₁) (fun _ ↦ 0) j
  let Rk : ANN := ANN.affineANN Waug w
  obtain ⟨Rk_g, hinG, houtG, hgate⟩ :=
    exists_ann_relu_gating hΩ 0 Rk (ANN.inDim_affineANN _ _) (ANN.outDim_affineANN _ _)
  let dropT : Matrix (Fin (d + 1 + 1)) (Fin (d + 1 + 1)) ℝ :=
    Matrix.of fun i j ↦ if i.val = d then 0 else if i = j then 1 else 0
  let Rk_const : ANN := Rk_g.comp (ANN.matrixANN dropT)
    (hinG.trans (ANN.outDim_matrixANN _).symm)
  have hinC : Rk_const.inDim = d + 1 + 1 :=
    (ANN.inDim_comp _ _ _).trans (ANN.inDim_matrixANN _)
  have houtC : Rk_const.outDim = d := (ANN.outDim_comp _ _ _).trans houtG
  let Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ) := fun p ↦
    Rk_const.realizeAt relu hinC houtC
      (Fin.append (Fin.append p.1 ![p.2])
        (indNet.realizeAt hinI houtI (switchingCode P p.1)) : Fin (d + 1 + 1) → ℝ)
  refine ⟨Nk, ⟨1, indNet, Rk_const, hinI, houtI, hinC, houtC, fun _ _ ↦ rfl⟩,
    fun x hx t ↦ ?_⟩
  have hdrop : ∀ s : ℝ,
      (ANN.matrixANN dropT).realizeAt relu (ANN.inDim_matrixANN dropT)
          (ANN.outDim_matrixANN dropT) (Fin.append (Fin.append x ![t]) ![s]) =
        Fin.append (Fin.append x ![0]) ![s] := by
    intro s
    rw [ANN.realizeAt_def]
    have hcastIn : castVec (ANN.inDim_matrixANN dropT) (Fin.append (Fin.append x ![t]) ![s]) =
        Fin.append (Fin.append x ![t]) ![s] := by ext i; rfl
    have hcastOut : ∀ v : Fin (ANN.matrixANN dropT).outDim → ℝ,
        castVec (ANN.outDim_matrixANN dropT).symm v = v := fun _ ↦ rfl
    rw [hcastIn, hcastOut, ANN.realize_matrixANN]
    ext i
    change ∑ j : Fin (d + 1 + 1),
        (if i.val = d then (0 : ℝ) else if i = j then 1 else 0) *
          Fin.append (Fin.append x ![t]) ![s] j =
      Fin.append (Fin.append x ![0]) ![s] i
    by_cases hid : i.val = d
    · simp only [hid, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hlt : i.val < d + 1 := by omega
      have hge : d ≤ i.val := by omega
      rw [append_apply_lt _ ![s] hlt, append_apply_ge x ![0] hge hlt]
      simp
    · simp only [hid, ↓reduceIte]
      have hsingle : (∑ j : Fin (d + 1 + 1), (if i = j then (1 : ℝ) else 0) *
          Fin.append (Fin.append x ![t]) ![s] j) =
          Fin.append (Fin.append x ![t]) ![s] i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hbi; simp [hbi.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      rw [hsingle]
      rcases lt_trichotomy i.val d with hlt | heq | hgt
      · rw [append_apply_lt _ ![s] (by omega), append_apply_lt _ ![s] (by omega),
          append_apply_lt x ![t] hlt, append_apply_lt x ![0] hlt]
      · exact False.elim (hid heq)
      · rw [append_apply_ge _ ![s] (by omega) i.isLt, append_apply_ge _ ![s] (by omega) i.isLt]
  have hRk_const : ∀ s : ℝ,
      Rk_const.realizeAt relu hinC houtC (Fin.append (Fin.append x ![t]) ![s]) =
        Rk_g.realizeAt relu hinG houtG
          ((Fin.append (Fin.append x ![0]) ![s] : Fin (d + 1 + 1) → ℝ)) := by
    intro s
    dsimp only [Rk_const]
    rw [ANN.realizeAt_comp Rk_g (ANN.matrixANN dropT) (hinG.trans (ANN.outDim_matrixANN _).symm)
      relu (ANN.inDim_matrixANN _) (ANN.outDim_matrixANN _) hinG houtG]
    rw [hdrop s]
  have hRk0 : Rk.realizeAt relu (ANN.inDim_affineANN Waug w) (ANN.outDim_affineANN Waug w)
      (Fin.append x ![0]) = W.mulVec x + w := by
    rw [ANN.realizeAt_def]
    dsimp only [Rk]
    have h1 : castVec (ANN.inDim_affineANN Waug w) (Fin.append x ![0]) = Fin.append x ![0] :=
      by ext i; rfl
    have h2 : ∀ v : Fin (ANN.affineANN Waug w).outDim → ℝ,
        castVec (ANN.outDim_affineANN Waug w).symm v = v := fun _ ↦ rfl
    rw [h1, h2, ANN.realize_affineANN]
    ext i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Waug, Matrix.of_apply,
      Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, Fin.append_left, zero_mul,
      Finset.sum_const_zero, add_zero]
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 0 := ⟨le_rfl, le_rfl⟩
  classical
  by_cases hmem : x ∈ (P.cells k).region
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hind0 : indNet.realizeAt hinI houtI (switchingCode P x) 0 = 1 := by
      rw [hind x hx.2, Set.indicator_of_mem hmem]
    have hind_vec : indNet.realizeAt hinI houtI (switchingCode P x) = ![1] := by
      ext i; fin_cases i; exact hind0
    dsimp only [Nk]
    rw [hind_vec, hRk_const 1]
    have hg1 := hgate x hx.1 0 ht0 1 (Or.inr rfl)
    simp only [↓reduceIte] at hg1
    rw [hg1, hRk0]
  · rw [Set.indicator_apply]
    simp only [hmem, ↓reduceIte]
    have hind0 : indNet.realizeAt hinI houtI (switchingCode P x) 0 = 0 := by
      rw [hind x hx.2, Set.indicator_of_notMem hmem]
    have hind_vec : indNet.realizeAt hinI houtI (switchingCode P x) = ![0] := by
      ext i; fin_cases i; exact hind0
    dsimp only [Nk]
    rw [hind_vec, hRk_const 0]
    have hg0 := hgate x hx.1 0 ht0 0 (Or.inl rfl)
    simp only [zero_ne_one, ↓reduceIte] at hg0
    exact hg0

/-- **Exact piecewise-affine representation on compacts** (`mainArxiv.tex:826-832`): for every
compact `Ω ⊂ ℝ^d` and polyhedral partition `P` satisfying `IsPartitionCover P`, every
piecewise-affine map `x ↦ ∑ k, 1_{P_k}(x) (W_k x + w_k)` equals the restriction over **all** of
`Ω × ℝ` (including `Ω ∩ Γ_P`) of an element `N ∈ F_P^d`, using `exactCellIndicatorANN`. -/
theorem exists_geomPreserving_piecewiseAffine {d K : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : IsCompact Ω)
    {P : PolyhedralPartition d K} (hP : IsPartitionCover P)
    (W : Fin K → Matrix (Fin d) (Fin d) ℝ) (w : Fin K → (Fin d → ℝ)) :
    ∃ N ∈ geomPreservingSubmodule P,
      ∀ x ∈ Ω, ∀ t : ℝ,
        N (x, t) = ∑ k : Fin K, (P.cells k).region.indicator (fun y ↦ (W k).mulVec y + w k) x := by
  have hterm : ∀ k : Fin K, ∃ Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ),
      IsGeomPreserving P Nk ∧
      ∀ x ∈ Ω, ∀ t : ℝ,
        Nk (x, t) = (P.cells k).region.indicator (fun y ↦ (W k).mulVec y + w k) x := fun k ↦ by
    obtain ⟨Nk, hGP, heq⟩ := exists_gated_affine_from_indicator hΩ P k (W k) (w k)
      (exactCellIndicatorANN P k) (inDim_exactCellIndicatorANN P k)
      (outDim_exactCellIndicatorANN P k) (S := Set.univ)
      (fun x _ ↦ realize_exactCellIndicatorANN_switchingCode hP k x)
    exact ⟨Nk, hGP, fun x hx t ↦ heq x ⟨hx, Set.mem_univ x⟩ t⟩
  choose N_k hGP_k heq_k using hterm
  refine ⟨∑ k : Fin K, N_k k, Submodule.sum_mem (geomPreservingSubmodule P) fun k _ ↦
    (mem_geomPreservingSubmodule_iff P).mpr (hGP_k k), fun x hx t ↦ ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq_k k x hx t

/-- Off `Γ_P`, exact piecewise-affine representation holds for arbitrary `PolyhedralPartition`s
(without `IsPartitionCover`) directly via `cellIndicatorANN`. -/
theorem exists_geomPreserving_piecewiseAffine_off_switchingSet {d K : ℕ} {Ω : Set (Fin d → ℝ)}
    (hΩ : IsCompact Ω) {P : PolyhedralPartition d K}
    (W : Fin K → Matrix (Fin d) (Fin d) ℝ) (w : Fin K → (Fin d → ℝ)) :
    ∃ N ∈ geomPreservingSubmodule P,
      ∀ x ∈ Ω \ switchingSet P, ∀ t : ℝ,
        N (x, t) = ∑ k : Fin K, (P.cells k).region.indicator (fun y ↦ (W k).mulVec y + w k) x := by
  have hterm : ∀ k : Fin K, ∃ Nk : (Fin d → ℝ) × ℝ → (Fin d → ℝ),
      IsGeomPreserving P Nk ∧
      ∀ x ∈ Ω \ switchingSet P, ∀ t : ℝ,
        Nk (x, t) = (P.cells k).region.indicator (fun y ↦ (W k).mulVec y + w k) x := fun k ↦ by
    obtain ⟨Nk, hGP, heq⟩ := exists_gated_affine_from_indicator hΩ P k (W k) (w k)
      (cellIndicatorANN P k) (inDim_cellIndicatorANN P k)
      (outDim_cellIndicatorANN P k) (S := (switchingSet P)ᶜ)
      (fun x hx ↦ realize_cellIndicatorANN_switchingCode P k hx)
    exact ⟨Nk, hGP, fun x hx t ↦ heq x ⟨hx.1, hx.2⟩ t⟩
  choose N_k hGP_k heq_k using hterm
  refine ⟨∑ k : Fin K, N_k k, Submodule.sum_mem (geomPreservingSubmodule P) fun k _ ↦
    (mem_geomPreservingSubmodule_iff P).mpr (hGP_k k), fun x hx t ↦ ?_⟩
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ ↦ heq_k k x hx t

end GatingAndApprox

/-! ### 2. Benchmark A Switching Code and Joint Intended-Domain Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Linear weight matrix `[[1, 0], [1, 0]]` in Benchmark A's binary switching code. -/
def benchmarkASwitchingMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun (_ j : Fin 2) ↦ if j.val = 0 then (1 : ℝ) else 0

/-- Binary switching code of **Benchmark A** (`mainArxiv.tex:1166-1179`):
`z_P(x) = H([[1, 0], [1, 0]] x + [1, -1])`. -/
noncomputable def benchmarkASwitchingCode (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  multidimAct heaviside (benchmarkASwitchingMatrix.mulVec x + ![1, -1])

/-- `benchmarkASwitchingCode` is realized by a depth-2 `JumpANN`. -/
theorem benchmarkASwitchingCode_realizable :
    ∃ (Φ : JumpANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 2),
      ∀ x : Fin 2 → ℝ, Φ.realizeAt hin hout x = benchmarkASwitchingCode x := by
  let Φ₁ : JumpANN := JumpANN.heavisideANN 2
  let Φ₂ : JumpANN := JumpANN.affineANN benchmarkASwitchingMatrix ![1, -1]
  let Φ : JumpANN := Φ₁.comp Φ₂
    ((JumpANN.inDim_heavisideANN 2).trans (JumpANN.outDim_affineANN _ _).symm)
  refine ⟨Φ, (JumpANN.inDim_comp _ _ _).trans (JumpANN.inDim_affineANN _ _),
    (JumpANN.outDim_comp _ _ _).trans (JumpANN.outDim_heavisideANN 2), fun x ↦ ?_⟩
  dsimp only [Φ]
  rw [JumpANN.realizeAt_comp Φ₁ Φ₂ _ (JumpANN.inDim_affineANN _ _) (JumpANN.outDim_affineANN _ _)
    (JumpANN.inDim_heavisideANN 2) (JumpANN.outDim_heavisideANN 2) x]
  have h₂ : Φ₂.realizeAt (JumpANN.inDim_affineANN _ _) (JumpANN.outDim_affineANN _ _) x =
      benchmarkASwitchingMatrix.mulVec x + ![1, -1] := rfl
  have h₁ : ∀ v : Fin 2 → ℝ,
      Φ₁.realizeAt (JumpANN.inDim_heavisideANN 2) (JumpANN.outDim_heavisideANN 2) v =
        multidimAct heaviside v := fun v ↦
    JumpANN.realize_heavisideANN 2 v
  rw [h₂, h₁]
  rfl

/-- Exact ternary-region encoding `(0, 0)`, `(1, 0)`, `(1, 1)` of `benchmarkASwitchingCode`
(`mainArxiv.tex:1179`). -/
theorem benchmarkASwitchingCode_eq (x : Fin 2 → ℝ) :
    (x 0 < -1 → benchmarkASwitchingCode x = ![0, 0]) ∧
      (-1 ≤ x 0 → x 0 < 1 → benchmarkASwitchingCode x = ![1, 0]) ∧
      (1 ≤ x 0 → benchmarkASwitchingCode x = ![1, 1]) := by
  have hval0 : (benchmarkASwitchingMatrix.mulVec x + ![(1 : ℝ), -1]) 0 = x 0 + 1 := by
    simp [benchmarkASwitchingMatrix, Matrix.mulVec, dotProduct]
  have hval1 : (benchmarkASwitchingMatrix.mulVec x + ![(1 : ℝ), -1]) 1 = x 0 - 1 := by
    simp [benchmarkASwitchingMatrix, Matrix.mulVec, dotProduct, sub_eq_add_neg]
  have h0 : benchmarkASwitchingCode x 0 = heaviside (x 0 + 1) := by
    change heaviside ((benchmarkASwitchingMatrix.mulVec x + ![(1 : ℝ), -1]) 0) = _
    rw [hval0]
  have h1 : benchmarkASwitchingCode x 1 = heaviside (x 0 - 1) := by
    change heaviside ((benchmarkASwitchingMatrix.mulVec x + ![(1 : ℝ), -1]) 1) = _
    rw [hval1]
  refine ⟨fun hm ↦ ?_, fun hm1 hm2 ↦ ?_, fun hm ↦ ?_⟩
  · ext i; fin_cases i
    · exact h0.trans (heaviside_of_neg (by linarith))
    · exact h1.trans (heaviside_of_neg (by linarith))
  · ext i; fin_cases i
    · exact h0.trans (heaviside_of_nonneg (by linarith))
    · exact h1.trans (heaviside_of_neg (by linarith))
  · ext i; fin_cases i
    · exact h0.trans (heaviside_of_nonneg (by linarith))
    · exact h1.trans (heaviside_of_nonneg (by linarith))

private lemma benchmarkAPartition_mem_switchingSet_iff (x : Fin 2 → ℝ) :
    x ∈ switchingSet benchmarkAPartition ↔ x 0 = -1 ∨ x 0 = 1 := by
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨⟨j, r⟩, rfl⟩ := (cellIndexEquiv benchmarkAPartition).surjective ℓ
    rw [stackedMargin_apply_equiv] at hℓ
    rcases j with ⟨j, hj⟩
    interval_cases j
    · fin_cases r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hℓ
      change (-1 : ℝ) - ((1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0 at hℓ
      left; linarith
    · fin_cases r
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hℓ
        change (1 : ℝ) - ((-1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0 at hℓ
        left; linarith
      · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hℓ
        change (1 : ℝ) - ((1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0 at hℓ
        right; linarith
    · fin_cases r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hℓ
      change (-1 : ℝ) - ((-1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0 at hℓ
      right; linarith
  · rintro (h | h)
    · refine ⟨cellIndexEquiv benchmarkAPartition ⟨0, ⟨0, Nat.zero_lt_one⟩⟩, ?_⟩
      rw [stackedMargin_apply_equiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change (-1 : ℝ) - ((1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0
      linarith
    · refine ⟨cellIndexEquiv benchmarkAPartition ⟨2, ⟨0, Nat.zero_lt_one⟩⟩, ?_⟩
      rw [stackedMargin_apply_equiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      change (-1 : ℝ) - ((-1 : ℝ) * x 0 + (0 : ℝ) * x 1) = 0
      linarith

private lemma pp04Partition_mem_switchingSet_iff (p : PP04Coefficients) (x : Fin 3 → ℝ) :
    x ∈ switchingSet (pp04Partition p) ↔ (pp04Hyperplane p).evalVec x = 0 := by
  rw [pp04Hyperplane_evalVec]
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨⟨j, r⟩, rfl⟩ := (cellIndexEquiv (pp04Partition p)).surjective ℓ
    rw [stackedMargin_apply_equiv] at hℓ
    rcases j with ⟨j, hj⟩
    interval_cases j
    · fin_cases r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hℓ
      change p.d - (-p.a * x 0 + -(-p.b) * x 1 + (-0) * x 2) = 0 at hℓ
      linarith
    · fin_cases r
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at hℓ
      change -p.d - (p.a * x 0 + (-p.b) * x 1 + 0 * x 2) = 0 at hℓ
      linarith
  · intro h
    refine ⟨cellIndexEquiv (pp04Partition p) ⟨0, ⟨0, Nat.zero_lt_one⟩⟩, ?_⟩
    rw [stackedMargin_apply_equiv, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change p.d - (-p.a * x 0 + -(-p.b) * x 1 + (-0) * x 2) = 0
    linarith

/-- Joint intended-domain witness: `thm:approx-piecewise-smooth` applies directly to **Benchmark A**
on `[-3, 3] × [-4, 4]` and `[0, 1]`. -/
theorem benchmarkA_approx_witness {ε : ℝ} (hε : 0 < ε) :
    let Ω : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-4 : ℝ) 4}
    ∃ N ∈ geomPreservingSubmodule benchmarkAPartition,
      sSup ((fun p : (Fin 2 → ℝ) × ℝ ↦ ‖benchmarkAField p.1 p.2 - N p‖) ''
        ((Ω \ switchingSet benchmarkAPartition) ×ˢ Set.Icc (0 : ℝ) 1)) < ε := by
  let Ω : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-4 : ℝ) 4}
  have hΩ_eq : Ω = Set.pi Set.univ (fun i : Fin 2 ↦
      if i = 0 then Set.Icc (-3 : ℝ) 3 else Set.Icc (-4 : ℝ) 4) := by
    ext x
    simp [Ω, Fin.forall_fin_two]
  have hΩ : IsCompact Ω := by
    rw [hΩ_eq]
    exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hcover : Ω \ switchingSet benchmarkAPartition =
      ⋃ k : Fin 3, Ω ∩ (benchmarkAPartition.cells k).region := by
    ext x
    simp only [Set.mem_sdiff, benchmarkAPartition_mem_switchingSet_iff, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hxΩ, hxnot⟩
      push Not at hxnot
      rcases lt_or_gt_of_ne hxnot.1 with hlt1 | hgt1
      · exact ⟨0, hxΩ, (mem_benchmarkACell_zero_iff x).mpr hlt1⟩
      · rcases lt_or_gt_of_ne hxnot.2 with hlt2 | hgt2
        · exact ⟨1, hxΩ, (mem_benchmarkACell_one_iff x).mpr ⟨hgt1, hlt2⟩⟩
        · exact ⟨2, hxΩ, (mem_benchmarkACell_two_iff x).mpr hgt2⟩
    · rintro ⟨k, hxΩ, hxk⟩
      refine ⟨hxΩ, ?_⟩
      fin_cases k
      · have h0 : x ∈ (benchmarkAPartition.cells 0).region := hxk
        rw [mem_benchmarkACell_zero_iff] at h0
        rintro (h | h) <;> linarith
      · have h1 : x ∈ (benchmarkAPartition.cells 1).region := hxk
        rw [mem_benchmarkACell_one_iff] at h1
        rintro (h | h) <;> linarith
      · have h2 : x ∈ (benchmarkAPartition.cells 2).region := hxk
        rw [mem_benchmarkACell_two_iff] at h2
        rintro (h | h) <;> linarith
  have hF : IsPiecewiseSmoothOn Ω benchmarkAPartition benchmarkAField benchmarkAFExt :=
    ⟨fun k ↦ (benchmarkAFExt_contDiff k).continuous.continuousOn,
      fun k ↦ (benchmarkAFExt_contDiff k).contDiffOn,
      fun k x hx t ↦ benchmarkA_isPiecewiseC1.2 k x hx.2 t⟩
  obtain ⟨N, hN_mem, _, hN_sup⟩ :=
    exists_geomPreserving_approx hΩ 1 benchmarkAPartition_isPartitionCover.1 hcover hF hε
  exact ⟨N, hN_mem, hN_sup⟩

/-- Joint intended-domain witness: exact piecewise-affine representation on all of
`[-3, 3] × [-4, 4]` (including the switching lines `q = ±1`) for **Benchmark A**. -/
theorem benchmarkA_piecewiseAffine_witness :
    let Ω : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-4 : ℝ) 4}
    let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      let α : ℝ := match k.val with | 0 => 9 / 10 | 1 => -(9 / 10) | _ => 9 / 10
      Matrix.of fun i j ↦ match i.val, j.val with
        | 0, 1 => 1
        | 1, 0 => -1
        | 1, 1 => -α
        | _, _ => 0
    ∃ N ∈ geomPreservingSubmodule benchmarkAPartition,
      ∀ x ∈ Ω, ∀ t : ℝ,
        N (x, t) = ∑ k : Fin 3,
          (benchmarkAPartition.cells k).region.indicator (fun y ↦ (W k).mulVec y) x := by
  let Ω : Set (Fin 2 → ℝ) := {x | x 0 ∈ Set.Icc (-3 : ℝ) 3 ∧ x 1 ∈ Set.Icc (-4 : ℝ) 4}
  have hΩ_eq : Ω = Set.pi Set.univ (fun i : Fin 2 ↦
      if i = 0 then Set.Icc (-3 : ℝ) 3 else Set.Icc (-4 : ℝ) 4) := by
    ext x
    simp [Ω, Fin.forall_fin_two]
  have hΩ : IsCompact Ω := by
    rw [hΩ_eq]
    exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  let W : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
    let α : ℝ := match k.val with | 0 => 9 / 10 | 1 => -(9 / 10) | _ => 9 / 10
    Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 1 => 1
      | 1, 0 => -1
      | 1, 1 => -α
      | _, _ => 0
  obtain ⟨N, hN_mem, hN_eq⟩ :=
    exists_geomPreserving_piecewiseAffine hΩ benchmarkAPartition_isPartitionCover W 0
  refine ⟨N, hN_mem, fun x hx t ↦ ?_⟩
  simpa using hN_eq x hx t

/-- Joint intended-domain witness: `thm:approx-piecewise-smooth` applies directly to **PP04**
(`pp04PaperCoefficients`) on `[0, 1]^3` and `[0, 1]`. -/
theorem pp04_approx_witness {ε : ℝ} (hε : 0 < ε) :
    let P := pp04Partition pp04PaperCoefficients
    let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
    ∃ N ∈ geomPreservingSubmodule P,
      sSup ((fun p : (Fin 3 → ℝ) × ℝ ↦ ‖pp04Field pp04PaperCoefficients p.1 p.2 - N p‖) ''
        ((Ω \ switchingSet P) ×ˢ Set.Icc (0 : ℝ) 1)) < ε := by
  let P := pp04Partition pp04PaperCoefficients
  let Ω : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
  have hΩ : IsCompact Ω := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hdisj : Pairwise (fun i j ↦ Disjoint (P.cells i).region (P.cells j).region) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    interval_cases i <;> interval_cases j
    · exact hij rfl
    · have h0 : x ∈ (P.cells 0).region := hxi
      have h1 : x ∈ (P.cells 1).region := hxj
      rw [mem_pp04Cell_zero_iff] at h0; rw [mem_pp04Cell_one_iff] at h1; linarith
    · have h1 : x ∈ (P.cells 1).region := hxi
      have h0 : x ∈ (P.cells 0).region := hxj
      rw [mem_pp04Cell_one_iff] at h1; rw [mem_pp04Cell_zero_iff] at h0; linarith
    · exact hij rfl
  have hcover : Ω \ switchingSet P = ⋃ k : Fin 2, Ω ∩ (P.cells k).region := by
    ext x
    dsimp only [P]
    simp only [Set.mem_sdiff, pp04Partition_mem_switchingSet_iff, Set.mem_iUnion,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨hxΩ, hxnot⟩
      rcases lt_or_gt_of_ne hxnot with hlt | hgt
      · exact ⟨1, hxΩ, (mem_pp04Cell_one_iff pp04PaperCoefficients x).mpr hlt⟩
      · exact ⟨0, hxΩ, (mem_pp04Cell_zero_iff pp04PaperCoefficients x).mpr hgt⟩
    · rintro ⟨k, hxΩ, hxk⟩
      refine ⟨hxΩ, ?_⟩
      fin_cases k
      · have h0 : x ∈ ((pp04Partition pp04PaperCoefficients).cells 0).region := hxk
        rw [mem_pp04Cell_zero_iff] at h0
        linarith
      · have h1 : x ∈ ((pp04Partition pp04PaperCoefficients).cells 1).region := hxk
        rw [mem_pp04Cell_one_iff] at h1
        linarith
  have hF : IsPiecewiseSmoothOn Ω P (pp04Field pp04PaperCoefficients)
      (pp04FExt pp04PaperCoefficients) :=
    ⟨fun k ↦ (pp04FExt_contDiff pp04PaperCoefficients k).continuous.continuousOn,
      fun k ↦ (pp04FExt_contDiff pp04PaperCoefficients k).contDiffOn,
      fun k x hx t ↦ (pp04_isPiecewiseC1 pp04PaperCoefficients).2 k x hx.2 t⟩
  obtain ⟨N, hN_mem, _, hN_sup⟩ := exists_geomPreserving_approx hΩ 1 hdisj hcover hF hε
  exact ⟨N, hN_mem, hN_sup⟩

end ConcreteWitnesses

end Papers.arxiv_2608_19785
