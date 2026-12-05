module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2602_02245.LinearAlgebra
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Frobenius

/-!
# One-Dimensional Matrix Product States: Canonical Form, Sampling, and Top-K Search

Formalization of §2 (`main.tex`, lines 80–320):

- **MPS representation and canonical form** (`eq:MPS`, `eq:mps_lq`, `eq:mps_can_1`):
  `MPSChain`, `MPS`, `IsRightIsometry`, `MPSChain.IsRightCanonical`, right-to-left thin-LQ
  canonicalization (`MPSChain.canonicalize`), exact norm identity (`MPSChain.norm_sq_eq_center`),
  and first-marginal identity (`MPSChain.firstMarginal_eq`, `eq:mps_marg1`).
- **Algorithm 1 (`alg:mps_sample`)**: recursive conditional sampling (`MPSChain.samplePMF`),
  exact conditioning invariant (`eq:evaluate_A1`–`eq:p2_mps`), the 1D chain rule
  (`eq:prod_rule`), and the perfect-sampling theorem `MPSChain.samplePMF_eq_measure`.
- **Local unitary basis change** (`main.tex`, lines 200–212): reduced density matrix
  `MPSChain.reducedDensityMatrix`, `IsDensityMatrix`, unitary rotation `U ρ Uᴴ`, diagonal
  Born probabilities, and spectral diagonalization.
- **Algorithm 2 (`alg:mps_top_K`)**: greedy top-$K$ search (`MPSChain.topKRun`), exact joint
  marginal identity (`eq:p2_mps_K`), exact Born probabilities of returned strings, and
  complete support recovery when `|supp(p)| ≤ K`.
- **Formalization-note counterexamples**: explicit counterexamples for the conditional vs.
  cumulative probability assignment in Algorithm 1 (lines 223, 226) and the double-counted
  prefix-probability update in Algorithm 2 (lines 282, 313).
-/

public section

namespace Papers.arxiv_2602_02245

open Matrix Finset

/-! ### Matrix Product State Chains and Right-Canonical Form -/

/-- A site tensor `Q : Fin d → Matrix (Fin m) (Fin n) ℂ` is **right-isometric** if
`∑ σ, Q σ * (Q σ)ᴴ = 1` (`main.tex`, lines 119, 134). -/
def IsRightIsometry {d m n : ℕ} (Q : Fin d → Matrix (Fin m) (Fin n) ℂ) : Prop :=
  ∑ σ : Fin d, Q σ * (Q σ)ᴴ = 1

/-- An open-left, closed-right 1D matrix product state chain of length `L`, local physical
dimension `d`, and left open virtual bond dimension `bL` (right boundary bond dimension `1`). -/
inductive MPSChain (d : ℕ) : ℕ → ℕ → Type where
  /-- Empty chain with right boundary dimension `1`. -/
  | nil : MPSChain d 0 1
  /-- Prepend a site tensor `head : Fin d → Matrix (Fin bL) (Fin bR) ℂ` to a chain of length `L`. -/
  | cons {L bL bR : ℕ}
      (head : Fin d → Matrix (Fin bL) (Fin bR) ℂ)
      (tail : MPSChain d L bR) : MPSChain d (L + 1) bL

/-- A closed 1D matrix product state (MPS) of length `L` and local physical dimension `d`
(`eq:MPS`, `main.tex`, lines 100–110): an `MPSChain` whose left
and right boundary bond dimensions are both `1`. -/
abbrev MPS (L d : ℕ) : Type := MPSChain d L 1

namespace MPSChain

/-- Maximum virtual bond dimension occurring in an `MPSChain`. -/
def maxBond {d : ℕ} : ∀ {L bL : ℕ}, MPSChain d L bL → ℕ
  | _, _, .nil => 1
  | _, bL, .cons _ tail => max bL tail.maxBond

/-- Contract an MPS chain at physical configuration `σ : Fin L → Fin d`, returning a vector
indexed by the left open virtual bond `Fin bL`. -/
def evalVec {d : ℕ} : ∀ {L bL : ℕ}, MPSChain d L bL → (Fin L → Fin d) → Fin bL → ℂ
  | _, _, .nil, _, _ => 1
  | _, _, .cons head tail, σ, a => (head (σ 0) *ᵥ tail.evalVec (σ ∘ Fin.succ)) a

/-- Every site in the chain is right-isometric. -/
def IsAllRightIsometric {d : ℕ} : ∀ {L bL : ℕ}, MPSChain d L bL → Prop
  | _, _, .nil => True
  | _, _, .cons head tail => IsRightIsometry head ∧ tail.IsAllRightIsometric

/-- All sites strictly after the head site (if any) are right-isometric. -/
def TailRightIsometric {d : ℕ} : ∀ {L bL : ℕ}, MPSChain d L bL → Prop
  | _, _, .nil => True
  | _, _, .cons _ tail => tail.IsAllRightIsometric

private lemma sum_dotProduct_mul_star_of_orthonormal {α : Type*} [Fintype α] {bR : ℕ}
    (f : α → Fin bR → ℂ)
    (horth : ∀ k k' : Fin bR, ∑ x : α, f x k * star (f x k') = if k = k' then 1 else 0)
    (u v : Fin bR → ℂ) :
    ∑ x : α, dotProduct u (f x) * star (dotProduct v (f x)) =
      ∑ k : Fin bR, u k * star (v k) := by
  calc
    ∑ x : α, dotProduct u (f x) * star (dotProduct v (f x))
        = ∑ x : α, ∑ k : Fin bR, ∑ k' : Fin bR,
            (u k * star (v k')) * (f x k * star (f x k')) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp only [dotProduct, star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [star_mul']
          ring
    _ = ∑ k : Fin bR, ∑ k' : Fin bR,
          (u k * star (v k')) * (∑ x : α, f x k * star (f x k')) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ k : Fin bR, ∑ k' : Fin bR, (u k * star (v k')) * (if k = k' then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
          rw [horth k k']
    _ = ∑ k : Fin bR, u k * star (v k) := by
          simp

/-- **Right-isometry contraction lemma**: if every site of `c : MPSChain d L bL` is
right-isometric, then the vectors `σ ↦ c.evalVec σ a` are orthonormal across `a : Fin bL`. -/
theorem sum_evalVec_mul_star {d : ℕ} :
    ∀ {L bL : ℕ} (c : MPSChain d L bL), c.IsAllRightIsometric →
      ∀ a b : Fin bL,
        ∑ σ : Fin L → Fin d, c.evalVec σ a * star (c.evalVec σ b) =
          if a = b then 1 else 0
  | _, _, .nil, _, a, b => by
    have hab : a = b := Subsingleton.elim a b
    subst hab
    simp [evalVec]
  | L + 1, bL, .cons (bR := bR) head tail, ⟨hHead, hTail⟩, a, b => by
    have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 1) ↦ Fin d)).symm
      (fun σ : Fin (L + 1) → Fin d ↦
        (MPSChain.cons head tail).evalVec σ a * star ((MPSChain.cons head tail).evalVec σ b))
      (fun p : Fin d × (Fin L → Fin d) ↦
        (head p.1 *ᵥ tail.evalVec p.2) a * star ((head p.1 *ᵥ tail.evalVec p.2) b))
      (fun σ ↦ by
        simp only [Fin.consEquiv_symm_apply, evalVec]
        rfl)
    rw [hsplit, Fintype.sum_prod_type]
    have hstep :
        ∀ σ₀ : Fin d,
          ∑ σ' : Fin L → Fin d,
              (head σ₀ *ᵥ tail.evalVec σ') a * star ((head σ₀ *ᵥ tail.evalVec σ') b) =
            (head σ₀ * (head σ₀)ᴴ) a b := by
      intro σ₀
      simpa only [Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        sum_dotProduct_mul_star_of_orthonormal tail.evalVec (sum_evalVec_mul_star tail hTail)
          (head σ₀ a) (head σ₀ b)
    simp_rw [hstep]
    have hiso := congr_fun (congr_fun hHead a) b
    simpa only [Matrix.sum_apply, Matrix.one_apply] using hiso

/-- Result of right-to-left thin-LQ canonicalization of an `MPSChain d L bL`: a right-isometric
chain `chain` with left bond `rank ≤ bL` and a left factor `Lmat` satisfying
`Lmat *ᵥ chain.evalVec σ = c.evalVec σ`. -/
structure CanonicalFactor {d L bL : ℕ} (c : MPSChain d L bL) where
  /-- Resulting left bond dimension. -/
  rank : ℕ
  /-- The resulting all-right-isometric MPS chain. -/
  chain : MPSChain d L rank
  /-- The absorbed left matrix factor. -/
  Lmat : Matrix (Fin bL) (Fin rank) ℂ
  /-- Every site of `chain` is right-isometric. -/
  isRightIso : chain.IsAllRightIsometric
  /-- Left bond dimension does not increase. -/
  rank_le : rank ≤ bL
  /-- Maximum bond dimension does not increase. -/
  maxBond_le : chain.maxBond ≤ c.maxBond
  /-- Exact preservation of the contracted vector. -/
  eval_eq : ∀ σ : Fin L → Fin d, Lmat *ᵥ chain.evalVec σ = c.evalVec σ

/-- Right-to-left thin-LQ canonicalization of any `MPSChain d L bL`
(`eq:mps_lq`, `main.tex`, lines 114–128). -/
noncomputable def canonicalizeChain {d : ℕ} :
    ∀ {L bL : ℕ} (c : MPSChain d L bL), CanonicalFactor c
  | _, _, .nil =>
    { rank := 1
      chain := .nil
      Lmat := 1
      isRightIso := trivial
      rank_le := le_refl 1
      maxBond_le := le_refl 1
      eval_eq := fun _ ↦ Matrix.one_mulVec _ }
  | _, bL, .cons head tail =>
    let fac := canonicalizeChain tail
    let A0 : Fin d → Matrix (Fin bL) (Fin fac.rank) ℂ := fun σ ↦ head σ * fac.Lmat
    let M : Matrix (Fin bL) (Fin d × Fin fac.rank) ℂ := Matrix.of fun a p ↦ A0 p.1 a p.2
    let lq := thinLQ M
    let Q0 : Fin d → Matrix (Fin lq.rank) (Fin fac.rank) ℂ :=
      fun σ ↦ Matrix.of fun a b ↦ lq.Q a (σ, b)
    { rank := lq.rank
      chain := .cons Q0 fac.chain
      Lmat := lq.L
      isRightIso := by
        refine ⟨?_, fac.isRightIso⟩
        ext a b
        have h := congr_fun (congr_fun lq.isometry a) b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type] at h
        simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q0,
          Matrix.of_apply] using h
      rank_le := lq.rank_le_rows
      maxBond_le := by
        change max lq.rank fac.chain.maxBond ≤ max bL tail.maxBond
        exact max_le_max lq.rank_le_rows fac.maxBond_le
      eval_eq := fun σ ↦ by
        ext a
        have hmul : lq.L * Q0 (σ 0) = A0 (σ 0) := by
          ext i j
          have h := congr_fun (congr_fun lq.eq_mul i) (σ 0, j)
          simpa only [Matrix.mul_apply, Q0, M, Matrix.of_apply] using h
        calc
          (lq.L *ᵥ (MPSChain.cons Q0 fac.chain).evalVec σ) a
              = ((lq.L * Q0 (σ 0)) *ᵥ fac.chain.evalVec (σ ∘ Fin.succ)) a := by
                change (lq.L *ᵥ (Q0 (σ 0) *ᵥ fac.chain.evalVec (σ ∘ Fin.succ))) a = _
                rw [Matrix.mulVec_mulVec]
          _ = (head (σ 0) *ᵥ (fac.Lmat *ᵥ fac.chain.evalVec (σ ∘ Fin.succ))) a := by
                rw [hmul]
                simp only [A0, Matrix.mulVec_mulVec]
          _ = (MPSChain.cons head tail).evalVec σ a := by
                rw [fac.eval_eq (σ ∘ Fin.succ)]
                rfl }

/-- The scalar amplitude `T(σ₁, …, σ_L) ∈ ℂ` represented by a closed `mps : MPS L d`. -/
def eval {L d : ℕ} (mps : MPS L d) (σ : Fin L → Fin d) : ℂ :=
  mps.evalVec σ 0

/-- The quantum state vector `|Ψ⟩ ∈ ℂ^{d^L}` represented by `mps : MPS L d`
(`eq:state`, `main.tex`, lines 83–88). -/
noncomputable def state {L d : ℕ} (mps : MPS L d) : EuclideanSpace ℂ (Fin L → Fin d) :=
  WithLp.toLp 2 mps.eval

/-- The Born probability `|T(σ)|²` of configuration `σ` (`eq:born`, line 147). -/
noncomputable def bornProb {L d : ℕ} (mps : MPS L d) (σ : Fin L → Fin d) : ℝ :=
  ‖mps.eval σ‖ ^ 2

/-- An MPS of length `L + 1` is in **right-canonical form** with orthogonality center at site `0`
(`eq:mps_can_1`, lines 122–129) if sites `1, …, L` are right-isometric. -/
def IsRightCanonical {L d : ℕ} (mps : MPS (L + 1) d) : Prop :=
  mps.TailRightIsometric

/-- Bring any nonempty MPS into exact right-canonical form with orthogonality center at site `0`
by right-to-left thin-LQ decompositions (`eq:mps_lq`, `eq:mps_can_1`, lines 114–128). -/
noncomputable def canonicalize {L d : ℕ} : MPS (L + 1) d → MPS (L + 1) d
  | .cons head tail =>
    let fac := tail.canonicalizeChain
    .cons (fun σ ↦ head σ * fac.Lmat) fac.chain

/-- `MPSChain.canonicalize` produces a right-canonical MPS. -/
theorem canonicalize_isRightCanonical {L d : ℕ} :
    ∀ mps : MPS (L + 1) d, mps.canonicalize.IsRightCanonical
  | .cons _ tail => tail.canonicalizeChain.isRightIso

/-- `MPSChain.canonicalize` does not increase the maximum virtual bond dimension. -/
theorem canonicalize_maxBond_le {L d : ℕ} :
    ∀ mps : MPS (L + 1) d, mps.canonicalize.maxBond ≤ mps.maxBond
  | .cons _ tail => by
    change max 1 tail.canonicalizeChain.chain.maxBond ≤ max 1 tail.maxBond
    exact max_le_max (le_refl 1) tail.canonicalizeChain.maxBond_le

/-- `MPSChain.canonicalize` preserves the represented wavefunction amplitude exactly. -/
theorem canonicalize_eval {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d) (σ : Fin (L + 1) → Fin d),
      mps.canonicalize.eval σ = mps.eval σ
  | .cons head tail, σ => by
    let fac := tail.canonicalizeChain
    change ((head (σ 0) * fac.Lmat) *ᵥ fac.chain.evalVec (σ ∘ Fin.succ)) 0 =
      (head (σ 0) *ᵥ tail.evalVec (σ ∘ Fin.succ)) 0
    rw [← Matrix.mulVec_mulVec, fac.eval_eq]

/-- The local marginal formula `p(σ₀) = Re Tr(B₀^{σ₀} (B₀^{σ₀})ᴴ)` from the orthogonality center
`B₀` (`eq:mps_marg1`, `alg:mps_sample` line 225). -/
noncomputable def centerMarginal {L d : ℕ} : MPS (L + 1) d → Fin d → ℝ
  | .cons head _, σ₀ => (Matrix.trace (head σ₀ * (head σ₀)ᴴ)).re

/-- `centerMarginal` equals the sum of squared moduli of the entries of `B₀^{σ₀}`. -/
theorem centerMarginal_eq_sum_sq {L d bR : ℕ}
    (head : Fin d → Matrix (Fin 1) (Fin bR) ℂ) (tail : MPSChain d L bR) (σ₀ : Fin d) :
    (MPSChain.cons head tail).centerMarginal σ₀ = ∑ k : Fin bR, ‖head σ₀ 0 k‖ ^ 2 := by
  change (Matrix.trace (head σ₀ * (head σ₀)ᴴ)).re = _
  rw [show (Matrix.trace (head σ₀ * (head σ₀)ᴴ)).re =
      RCLike.re (Matrix.trace (head σ₀ * (head σ₀)ᴴ)) from rfl,
    Matrix.re_trace_mul_conjTranspose_self, Fin.sum_univ_one]

/-- `centerMarginal` is nonnegative. -/
theorem centerMarginal_nonneg {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d) (σ₀ : Fin d), 0 ≤ mps.centerMarginal σ₀
  | .cons head tail, σ₀ => by
    rw [centerMarginal_eq_sum_sq]
    exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **First marginal identity (`eq:mps_marg1`, lines 160–167)**: in right-canonical form, tracing
out `σ₁, …, σ_L` from `|T(σ₀, σ₁, …, σ_L)|²` yields `Re Tr(B₀^{σ₀} (B₀^{σ₀})ᴴ)`. -/
theorem firstMarginal_eq {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d), mps.IsRightCanonical → ∀ σ₀ : Fin d,
      ∑ σ' : Fin L → Fin d, mps.bornProb (Fin.cons σ₀ σ') = mps.centerMarginal σ₀
  | .cons (bR := bR) head tail, hCanon, σ₀ => by
    have hre :
        ∀ σ' : Fin L → Fin d,
          ((MPSChain.cons head tail).bornProb (Fin.cons σ₀ σ') : ℂ) =
            (MPSChain.cons head tail).eval (Fin.cons σ₀ σ') *
              star ((MPSChain.cons head tail).eval (Fin.cons σ₀ σ')) := by
      intro σ'
      rw [bornProb, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp_rw [hre]
    have hsum :
        ∑ σ' : Fin L → Fin d,
            (MPSChain.cons head tail).eval (Fin.cons σ₀ σ') *
              star ((MPSChain.cons head tail).eval (Fin.cons σ₀ σ')) =
          ∑ k : Fin bR, head σ₀ 0 k * star (head σ₀ 0 k) := by
      have heval : ∀ σ' : Fin L → Fin d,
          (MPSChain.cons head tail).eval (Fin.cons σ₀ σ') =
            dotProduct (head σ₀ 0) (tail.evalVec σ') := by
        intro σ'
        have h0 : (Fin.cons σ₀ σ' : Fin (L + 1) → Fin d) 0 = σ₀ := rfl
        have hcomp : ((Fin.cons σ₀ σ' : Fin (L + 1) → Fin d) ∘ Fin.succ) = σ' := by
          funext i; simp
        change (head ((Fin.cons σ₀ σ' : Fin (L + 1) → Fin d) 0) *ᵥ
          tail.evalVec ((Fin.cons σ₀ σ' : Fin (L + 1) → Fin d) ∘ Fin.succ)) 0 = _
        rw [h0, hcomp, Matrix.mulVec]
      simp_rw [heval]
      exact sum_dotProduct_mul_star_of_orthonormal tail.evalVec
        (tail.sum_evalVec_mul_star hCanon) (head σ₀ 0) (head σ₀ 0)
    rw [hsum, centerMarginal_eq_sum_sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **MPS norm identity (`main.tex`, line 129)**: in right-canonical form, the squared norm of the
full state equals the squared Frobenius norm of the orthogonality center `B₀`. -/
theorem norm_sq_eq_center {L d : ℕ} (mps : MPS (L + 1) d) (hCanon : mps.IsRightCanonical) :
    ‖mps.state‖ ^ 2 = ∑ σ₀ : Fin d, mps.centerMarginal σ₀ := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsplit := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (L + 1) ↦ Fin d)).symm
    (fun σ : Fin (L + 1) → Fin d ↦ ‖mps.state.ofLp σ‖ ^ 2)
    (fun p : Fin d × (Fin L → Fin d) ↦ mps.bornProb (Fin.cons p.1 p.2))
    (fun σ ↦ by
      simp only [Fin.consEquiv_symm_apply, state, bornProb]
      congr 3
      funext i
      refine Fin.cases rfl (fun _ ↦ rfl) i)
  rw [hsplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ mps.firstMarginal_eq hCanon σ₀

/-! ### Local Unitary Basis Change and Reduced Density Matrix (lines 200–212) -/

/-- The single-site reduced density matrix `ρ(σ, σ') = Tr(B₀^σ (B₀^{σ'})ᴴ)` at the orthogonality
center (`main.tex`, lines 200–203). -/
noncomputable def reducedDensityMatrix {L d : ℕ} : MPS (L + 1) d → Matrix (Fin d) (Fin d) ℂ
  | .cons head _ => Matrix.of fun σ σ' ↦ Matrix.trace (head σ * (head σ')ᴴ)

/-- The diagonal of `reducedDensityMatrix` equals `centerMarginal`. -/
theorem reducedDensityMatrix_diag {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d) (σ : Fin d),
      (mps.reducedDensityMatrix σ σ).re = mps.centerMarginal σ
  | .cons _ _, _ => rfl

open scoped ComplexOrder in
/-- For a normalized right-canonical MPS, `reducedDensityMatrix` is a genuine quantum density
matrix (`Cslib.Quantum.IsDensityMatrix`: positive semidefinite with trace `1`). -/
theorem isDensityMatrix_reducedDensityMatrix {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d), mps.IsRightCanonical → ‖mps.state‖ = 1 →
      Cslib.Quantum.IsDensityMatrix mps.reducedDensityMatrix
  | .cons (bR := bR) head tail, hCanon, hNorm => by
    let B : Matrix (Fin d) (Fin bR) ℂ := Matrix.of fun σ k ↦ head σ 0 k
    have hρ : (MPSChain.cons head tail).reducedDensityMatrix = B * Bᴴ := by
      ext σ σ'
      simp [reducedDensityMatrix, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply, B]
    refine ⟨?_, ?_⟩
    · rw [hρ]
      simpa only [Matrix.conjTranspose_conjTranspose] using
        Matrix.posSemidef_conjTranspose_mul_self Bᴴ
    · rw [hρ]
      have htr_re : (Matrix.trace (B * Bᴴ)).re = 1 := by
        have h1 : (Matrix.trace (B * Bᴴ)).re =
            ∑ σ : Fin d, (MPSChain.cons head tail).centerMarginal σ := by
          rw [show (Matrix.trace (B * Bᴴ)).re = RCLike.re (Matrix.trace (B * Bᴴ)) from rfl,
            Matrix.re_trace_mul_conjTranspose_self]
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [centerMarginal_eq_sum_sq]
          rfl
        rw [h1, ← (MPSChain.cons head tail).norm_sq_eq_center hCanon, hNorm, one_pow]
      have htr_im : (Matrix.trace (B * Bᴴ)).im = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.im_sum]
        refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj]
        exact Complex.ofReal_im _
      exact Complex.ext htr_re htr_im

/-- Apply a local unitary change of basis `U ∈ U(d)` to site `0` of an MPS
(`main.tex`, lines 204–212). -/
def rotateSiteZero {L d : ℕ} : MPS (L + 1) d → Matrix (Fin d) (Fin d) ℂ → MPS (L + 1) d
  | .cons head tail, U => .cons (fun γ ↦ ∑ σ : Fin d, U γ σ • head σ) tail

/-- Rotating site `0` preserves right-canonical form. -/
theorem rotateSiteZero_isRightCanonical {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d), mps.IsRightCanonical → ∀ U : Matrix (Fin d) (Fin d) ℂ,
      (mps.rotateSiteZero U).IsRightCanonical
  | .cons _ _, hCanon, _ => hCanon

/-- Rotating site `0` by a unitary `U` conjugates the reduced density matrix:
`ρ_U = U * ρ * Uᴴ` (`main.tex`, lines 204–207). -/
theorem reducedDensityMatrix_rotateSiteZero {L d : ℕ} :
    ∀ (mps : MPS (L + 1) d) (U : Matrix (Fin d) (Fin d) ℂ),
      (mps.rotateSiteZero U).reducedDensityMatrix =
        Cslib.Quantum.densityConj U mps.reducedDensityMatrix
  | .cons (bR := bR) head _, U => by
    ext γ γ'
    rw [Cslib.Quantum.densityConj_apply]
    simp only [reducedDensityMatrix, rotateSiteZero, Matrix.of_apply, Matrix.trace,
      Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one]
    calc
      ∑ k : Fin bR,
          (∑ σ : Fin d, U γ σ * head σ 0 k) * star (∑ σ' : Fin d, U γ' σ' * head σ' 0 k)
          = ∑ k : Fin bR, ∑ σ : Fin d, ∑ σ' : Fin d,
              (U γ σ * (head σ 0 k * star (head σ' 0 k))) * star (U γ' σ') := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ' _ ↦ ?_
            rw [star_mul']
            ring
      _ = ∑ σ' : Fin d, (∑ σ : Fin d, U γ σ *
            (∑ k : Fin bR, head σ 0 k * star (head σ' 0 k))) * star (U γ' σ') := by
            rw [Finset.sum_comm]
            trans ∑ σ : Fin d, ∑ σ' : Fin d,
                (U γ σ * (∑ k : Fin bR, head σ 0 k * star (head σ' 0 k))) * star (U γ' σ')
            · refine Finset.sum_congr rfl fun σ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ' _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun σ' _ ↦ ?_
              rw [Finset.sum_mul]

/-- The transformed reduced density matrix `ρ_U` under `U ∈ U(d)` is a valid density matrix
(`main.tex`, lines 208–212). -/
theorem isDensityMatrix_rotateSiteZero {L d : ℕ} (mps : MPS (L + 1) d)
    (hCanon : mps.IsRightCanonical) (hNorm : ‖mps.state‖ = 1)
    {U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    Cslib.Quantum.IsDensityMatrix (mps.rotateSiteZero U).reducedDensityMatrix := by
  rw [reducedDensityMatrix_rotateSiteZero, Cslib.Quantum.densityConj_apply]
  exact (mps.isDensityMatrix_reducedDensityMatrix hCanon hNorm).conj_unitary hU

open scoped ComplexOrder in
/-- There exists a unitary basis change `U ∈ U(d)` that diagonalizes the reduced density matrix
`ρ` (`main.tex`, line 212). -/
theorem exists_unitary_diagonalizing_reducedDensityMatrix {L d : ℕ} (mps : MPS (L + 1) d)
    (hCanon : mps.IsRightCanonical) (hNorm : ‖mps.state‖ = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Fin d) ℂ,
      ∀ γ γ' : Fin d, γ ≠ γ' →
        (mps.rotateSiteZero U).reducedDensityMatrix γ γ' = 0 := by
  have hHerm : mps.reducedDensityMatrix.IsHermitian :=
    (mps.isDensityMatrix_reducedDensityMatrix hCanon hNorm).posSemidef.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hV : V ∈ Matrix.unitaryGroup (Fin d) ℂ := hHerm.eigenvectorUnitary.property
  have hVH : Vᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa only [star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hV
  refine ⟨Vᴴ, hVH, fun γ γ' hne ↦ ?_⟩
  rw [reducedDensityMatrix_rotateSiteZero, Cslib.Quantum.densityConj_apply,
    Matrix.conjTranspose_conjTranspose]
  have hspec := hHerm.spectral_theorem
  have hVV : Vᴴ * V = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hV
  have hdiag : Vᴴ * mps.reducedDensityMatrix * V =
      Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
    calc
      Vᴴ * mps.reducedDensityMatrix * V
          = Vᴴ * (V * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * Vᴴ) * V := by
            conv_lhs => rw [hspec]
            rfl
      _ = (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) := by
            rw [hVV, Matrix.one_mul, Matrix.mul_one]
  rw [hdiag, Matrix.diagonal_apply_ne _ hne]

/-! ### Algorithm 1: Exact Sampling from a Right-Canonical MPS (`alg:mps_sample`) -/

/-- The first-site marginal `PMF (Fin d)` of a normalized right-canonical MPS (`eq:mps_marg1`). -/
noncomputable def firstMarginalPMF {L d : ℕ} (mps : MPS (L + 1) d)
    (hCanon : mps.IsRightCanonical) (hNorm : ‖mps.state‖ = 1) : PMF (Fin d) :=
  PMF.ofFintype (fun σ₀ ↦ ENNReal.ofReal (mps.centerMarginal σ₀)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ₀ _ ↦ mps.centerMarginal_nonneg σ₀),
      ← mps.norm_sq_eq_center hCanon, hNorm, one_pow, ENNReal.ofReal_one]

/-- Evaluation of `firstMarginalPMF`. -/
theorem firstMarginalPMF_apply {L d : ℕ} (mps : MPS (L + 1) d)
    (hCanon : mps.IsRightCanonical) (hNorm : ‖mps.state‖ = 1) (σ₀ : Fin d) :
    mps.firstMarginalPMF hCanon hNorm σ₀ = ENNReal.ofReal (mps.centerMarginal σ₀) := by
  simp [firstMarginalPMF]

/-- Condition a right-canonical `(L + 2)`-site MPS on site-0 outcome `s₀` (`eq:evaluate_A1`,
`eq:A2_def`, lines 168–187): project out `s₀` from `B₀`, scale by `1 / √p(s₀)`, and contract
with `Q₁` to form the new orthogonality center `B₁`. -/
noncomputable def condStep {L d : ℕ} : MPS (L + 2) d → Fin d → MPS (L + 1) d
  | .cons B0 (.cons Q1 tail), s₀ =>
    let p0 := (MPSChain.cons B0 (.cons Q1 tail)).centerMarginal s₀
    .cons (fun σ₁ ↦ (((Real.sqrt p0)⁻¹ : ℝ) : ℂ) • (B0 s₀ * Q1 σ₁)) tail

/-- `condStep` preserves right-canonical form. -/
theorem condStep_isRightCanonical {L d : ℕ} :
    ∀ (mps : MPS (L + 2) d), mps.IsRightCanonical → ∀ s₀ : Fin d,
      (mps.condStep s₀).IsRightCanonical
  | .cons _ (.cons _ _), hCanon, _ => hCanon.2

/-- Exact amplitude relation for `condStep` (`eq:mps_left_can_s1`, lines 174–183):
`T_{condStep}(σ₁, …, σ_L) = (1 / √p(s₀)) * T(s₀, σ₁, …, σ_L)`. -/
theorem condStep_eval {L d : ℕ} :
    ∀ (mps : MPS (L + 2) d) (s₀ : Fin d) (σ' : Fin (L + 1) → Fin d),
      (mps.condStep s₀).eval σ' =
        (((Real.sqrt (mps.centerMarginal s₀))⁻¹ : ℝ) : ℂ) * mps.eval (Fin.cons s₀ σ')
  | .cons B0 (.cons Q1 tail), s₀, σ' => by
    simp only [condStep, eval, MPSChain.evalVec, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul,
      ← Matrix.mulVec_mulVec]
    congr 1

/-- For any outcome `s₀` with positive marginal probability, `condStep mps s₀` is normalized. -/
theorem condStep_norm {L d : ℕ} (mps : MPS (L + 2) d) (hCanon : mps.IsRightCanonical)
    {s₀ : Fin d} (hp : 0 < mps.centerMarginal s₀) :
    ‖(mps.condStep s₀).state‖ = 1 := by
  have hsq : ‖(mps.condStep s₀).state‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm :
        ∀ σ' : Fin (L + 1) → Fin d,
          ‖(mps.condStep s₀).state.ofLp σ'‖ ^ 2 =
            (mps.centerMarginal s₀)⁻¹ * mps.bornProb (Fin.cons s₀ σ') := by
      intro σ'
      change ‖(mps.condStep s₀).eval σ'‖ ^ 2 = _
      rw [condStep_eval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
        Real.sq_sqrt (le_of_lt hp), bornProb]
    simp_rw [hterm]
    rw [← Finset.mul_sum, mps.firstMarginal_eq hCanon s₀, inv_mul_cancel₀ (ne_of_gt hp)]
  nlinarith [norm_nonneg (mps.condStep s₀).state]

/-- The conditional marginal at site `1` obtained from `B₁` equals `p(s₀, σ₁) / p(s₀)`
(`eq:p2_mps`, lines 188–195). -/
theorem condStep_marginal_eq {L d : ℕ} (mps : MPS (L + 2) d) (hCanon : mps.IsRightCanonical)
    {s₀ : Fin d} (hp : 0 < mps.centerMarginal s₀) (σ₁ : Fin d) :
    (mps.condStep s₀).centerMarginal σ₁ =
      (∑ σ'' : Fin L → Fin d, mps.bornProb (Fin.cons s₀ (Fin.cons σ₁ σ''))) /
        mps.centerMarginal s₀ := by
  rw [← (mps.condStep s₀).firstMarginal_eq (mps.condStep_isRightCanonical hCanon s₀) σ₁,
    div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ'' _ ↦ ?_
  rw [bornProb, condStep_eval, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (le_of_lt hp), bornProb]

/-- **Algorithm 1 (`alg:mps_sample`, lines 215–233)**: recursive exact sampling from a normalized
right-canonical MPS of length `L + 1`. -/
noncomputable def samplePMF :
    ∀ {L d : ℕ} (mps : MPS (L + 1) d), mps.IsRightCanonical → ‖mps.state‖ = 1 →
      PMF (Fin (L + 1) → Fin d)
  | 0, _, mps, hCanon, hNorm =>
    (mps.firstMarginalPMF hCanon hNorm).map (fun s₀ _ ↦ s₀)
  | _ + 1, _, mps, hCanon, hNorm =>
    (mps.firstMarginalPMF hCanon hNorm).bind fun s₀ ↦ by
      classical
      exact if hp : 0 < mps.centerMarginal s₀ then
        (samplePMF (mps.condStep s₀) (mps.condStep_isRightCanonical hCanon s₀)
          (mps.condStep_norm hCanon hp)).map (Fin.cons s₀)
      else
        PMF.pure (fun _ ↦ s₀)

/-- **Perfect Sampling Theorem for Algorithm 1 (`alg:mps_sample`, line 198)**:
for every normalized right-canonical MPS `mps` of length `L + 1`, the distribution produced by
Algorithm 1 equals the exact Born probability distribution `Cslib.Quantum.measure mps.state`. -/
theorem samplePMF_eq_measure :
    ∀ {L d : ℕ} (mps : MPS (L + 1) d) (hCanon : mps.IsRightCanonical) (hNorm : ‖mps.state‖ = 1),
      mps.samplePMF hCanon hNorm = Cslib.Quantum.measure mps.state hNorm
  | 0, d, mps, hCanon, hNorm => by
    ext σ
    rw [samplePMF, PMF.map_apply, tsum_fintype, Cslib.Quantum.measure_apply]
    rw [Finset.sum_eq_single (σ 0)
      (fun s₀ _ hs ↦ by
        simp only [ite_eq_right_iff]
        intro heq
        exact absurd (congr_fun heq 0).symm hs)
      (by simp)]
    have heq : σ = fun _ : Fin 1 ↦ σ 0 := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    rw [ite_eq_left_of_eq_true _ _ (eq_true heq), firstMarginalPMF_apply]
    have hmarg := mps.firstMarginal_eq hCanon (σ 0)
    have hcons : (Fin.cons (σ 0) (default : Fin 0 → Fin d) : Fin 1 → Fin d) = σ := by
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst hi
      rfl
    have hsum1 : ∑ σ' : Fin 0 → Fin d, mps.bornProb (Fin.cons (σ 0) σ') = mps.bornProb σ := by
      rw [Fintype.sum_unique, hcons]
    rw [← hmarg, hsum1]
    rfl
  | L + 1, d, mps, hCanon, hNorm => by
    classical
    ext σ
    rw [samplePMF, PMF.bind_apply, tsum_fintype, Cslib.Quantum.measure_apply]
    have hterm :
        ∀ s₀ : Fin d,
          mps.firstMarginalPMF hCanon hNorm s₀ *
              (if hp : 0 < mps.centerMarginal s₀ then
                ((mps.condStep s₀).samplePMF (mps.condStep_isRightCanonical hCanon s₀)
                  (mps.condStep_norm hCanon hp)).map (Fin.cons s₀)
              else
                PMF.pure (fun _ ↦ s₀)) σ =
            if s₀ = σ 0 then ENNReal.ofReal (‖mps.state.ofLp σ‖ ^ 2) else 0 := by
      intro s₀
      by_cases hp : 0 < mps.centerMarginal s₀
      · simp only [hp, ↓reduceDIte]
        rw [samplePMF_eq_measure (mps.condStep s₀) (mps.condStep_isRightCanonical hCanon s₀)
          (mps.condStep_norm hCanon hp), PMF.map_apply, tsum_fintype, firstMarginalPMF_apply]
        by_cases hs : s₀ = σ 0
        · subst hs
          simp only [↓reduceIte]
          have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
            funext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          rw [Finset.sum_eq_single (σ ∘ Fin.succ)
            (fun σ' _ hne ↦ by
              simp only [ite_eq_right_iff]
              intro heq
              exfalso
              apply hne
              funext i
              simpa using (congr_fun heq i.succ).symm)
            (by simp), hcons]
          simp only [↓reduceIte, Cslib.Quantum.measure_apply]
          rw [← ENNReal.ofReal_mul (le_of_lt hp)]
          congr 1
          change mps.centerMarginal (σ 0) * ‖(mps.condStep (σ 0)).eval (σ ∘ Fin.succ)‖ ^ 2 =
            ‖mps.eval σ‖ ^ 2
          rw [condStep_eval, hcons, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
            Real.sq_sqrt (le_of_lt hp), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul]
        · simp only [hs, ↓reduceIte]
          rw [mul_eq_zero]
          right
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          exact ite_eq_right_of_eq_false _ _ (eq_false fun heq ↦
            hs (by simpa using (congr_fun heq 0).symm))
      · have hp0 : mps.centerMarginal s₀ = 0 :=
          le_antisymm (not_lt.mp hp) (mps.centerMarginal_nonneg s₀)
        have hd :
            (if hp' : 0 < mps.centerMarginal s₀ then
              ((mps.condStep s₀).samplePMF (mps.condStep_isRightCanonical hCanon s₀)
                (mps.condStep_norm hCanon hp')).map (Fin.cons s₀)
            else
              PMF.pure (fun _ ↦ s₀)) = PMF.pure (fun _ ↦ s₀) :=
          dite_eq_right_iff.mpr fun h ↦ absurd h hp
        rw [hd, firstMarginalPMF_apply, hp0, ENNReal.ofReal_zero, zero_mul]
        by_cases hs : s₀ = σ 0
        · subst hs
          simp only [↓reduceIte]
          have hmarg := mps.firstMarginal_eq hCanon (σ 0)
          rw [hp0] at hmarg
          have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
            funext i
            refine Fin.cases rfl (fun _ ↦ rfl) i
          have hle : mps.bornProb σ ≤ ∑ σ' : Fin (L + 1) → Fin d,
              mps.bornProb (Fin.cons (σ 0) σ') := by
            conv_lhs => rw [← hcons]
            exact Finset.single_le_sum (f := fun σ' ↦ mps.bornProb (Fin.cons (σ 0) σ'))
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (σ ∘ Fin.succ))
          have hb0 : mps.bornProb σ = 0 := le_antisymm (hmarg ▸ hle) (sq_nonneg _)
          change 0 = ENNReal.ofReal (mps.bornProb σ)
          rw [hb0, ENNReal.ofReal_zero]
        · simp [hs]
    simp_rw [hterm]
    simp

/-- **1D Probability Chain Rule (`eq:prod_rule`, lines 154–157)**: for any MPS and
configuration `σ` with positive first marginal, `|T(σ)|²` equals the product of the first
marginal and the conditioned residual probability. -/
theorem born_chain_rule_step {L d : ℕ} (mps : MPS (L + 2) d)
    (σ : Fin (L + 2) → Fin d) (hp : 0 < mps.centerMarginal (σ 0)) :
    mps.bornProb σ =
      mps.centerMarginal (σ 0) * (mps.condStep (σ 0)).bornProb (σ ∘ Fin.succ) := by
  have hcons : Fin.cons (σ 0) (σ ∘ Fin.succ) = σ := by
    funext i; refine Fin.cases rfl (fun _ ↦ rfl) i
  simp only [bornProb]
  rw [condStep_eval, hcons, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (le_of_lt hp), ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hp), one_mul]

/-! ### Algorithm 2: MPS Greedy Top-K Search (`alg:mps_top_K`, lines 236–320) -/

/-- State carried across sites in Algorithm 2 (`alg:mps_top_K`): `count` retained partial
configurations of length `len`, their unnormalized boundary tensors `tensors k : 1 × bondDim`,
and their computed joint marginal probabilities `probs k`. -/
structure MPSTopKState (len d bondDim : ℕ) where
  /-- Number of retained partial configurations (`≤ K`). -/
  count : ℕ
  /-- Retained partial configurations of length `len`. -/
  strings : Fin count → (Fin len → Fin d)
  /-- Computed exact joint marginal probabilities of the retained prefixes. -/
  probs : Fin count → ℝ
  /-- Unnormalized projected boundary vectors `S_len^k` of size `1 × bondDim`. -/
  tensors : Fin count → Matrix (Fin 1) (Fin bondDim) ℂ

/-- One greedy top-$K$ expansion step along a right-canonical MPS chain: contract `S_{i-1}^k`
with `Q_i^{σ_i}`, compute `p(k, σ_i) = Re Tr(B_i^{k,σ_i} (B_i^{k,σ_i})ᴴ)`, and select the
top-$K$ pairs `(k^(m), σ_i^(m))` (`eq:A2_def_K`–`eq:evaluate_A2_K`, lines 263–291). -/
noncomputable def topKStep {len d bL bR : ℕ} (K : ℕ)
    (st : MPSTopKState len d bL)
    (Q : Fin d → Matrix (Fin bL) (Fin bR) ℂ) :
    MPSTopKState (len + 1) d bR :=
  let B : Fin st.count × Fin d → Matrix (Fin 1) (Fin bR) ℂ :=
    fun p ↦ st.tensors p.1 * Q p.2
  let score : Fin st.count × Fin d → ℝ :=
    fun p ↦ (Matrix.trace (B p * (B p)ᴴ)).re
  let sel := topKFun K score
  { count := min K (Fintype.card (Fin st.count × Fin d))
    strings := fun m ↦ Fin.snoc (st.strings (sel m).1) (sel m).2
    probs := fun m ↦ score (sel m)
    tensors := fun m ↦ B (sel m) }

/-- Auxiliary recursive sweep of Algorithm 2 across a remaining MPS chain `rem`. -/
noncomputable def topKSweep (K : ℕ) :
    ∀ {len r d bL : ℕ}, MPSChain d r bL →
      MPSTopKState len d bL → MPSTopKState (len + r) d 1
  | _, _, _, _, .nil, st => st
  | len, r + 1, d, _, .cons head tail, st =>
    let res := topKSweep K tail (topKStep K st head)
    { count := res.count
      strings := fun m i ↦ res.strings m (i.cast (by omega))
      probs := res.probs
      tensors := res.tensors }

/-- **Algorithm 2 (`alg:mps_top_K`, lines 294–320)**: greedy search for up to `K` high-probability
configurations of a right-canonical MPS of length `L + 1`, using the unnormalized projection
update `p_i(m) = Re Tr(B_i^{k^(m), σ_i^(m)} (B_i^{k^(m), σ_i^(m)})ᴴ)`. -/
noncomputable def topKRun {L d : ℕ} (mps : MPS (L + 1) d) (K : ℕ) :
    MPSTopKState (L + 1) d 1 :=
  let init : MPSTopKState 0 d 1 :=
    { count := 1
      strings := fun _ i ↦ i.elim0
      probs := fun _ ↦ 1
      tensors := fun _ ↦ 1 }
  let res := topKSweep K mps init
  { count := res.count
    strings := fun m i ↦ res.strings m (i.cast (by omega))
    probs := res.probs
    tensors := res.tensors }

private lemma fin_append_snoc_eq {len r d : ℕ} (u : Fin len → Fin d) (a : Fin d)
    (v : Fin r → Fin d) :
    (fun i : Fin (len + (r + 1)) ↦
      Fin.append (Fin.snoc u a) v (i.cast (by omega))) =
      Fin.append u (Fin.cons a v) := by
  funext i
  refine Fin.addCases (fun i1 ↦ ?_) (fun i2 ↦ ?_) i
  · rw [Fin.append_left]
    have hcast : (Fin.castAdd (r + 1) i1).cast (by omega) = Fin.castAdd r i1.castSucc := rfl
    rw [hcast, Fin.append_left, Fin.snoc_castSucc]
  · rw [Fin.append_right]
    refine Fin.cases ?_ (fun i2' ↦ ?_) i2
    · have hcast : (Fin.natAdd len (0 : Fin (r + 1))).cast (by omega) =
          Fin.castAdd r (Fin.last len) := Fin.ext (by simp)
      rw [hcast, Fin.append_left, Fin.snoc_last, Fin.cons_zero]
    · have hcast : (Fin.natAdd len i2'.succ).cast (by omega) = Fin.natAdd (len + 1) i2' :=
        Fin.ext (by simp; omega)
      rw [hcast, Fin.append_right, Fin.cons_succ]

private lemma topKStep_score_eq {len r d bL bR : ℕ}
    (head : Fin d → Matrix (Fin bL) (Fin bR) ℂ) (tail : MPSChain d r bR)
    (hIso : tail.IsAllRightIsometric)
    (st : MPSTopKState len d bL)
    (target : (Fin (len + (r + 1)) → Fin d) → ℂ)
    (hEx : ∀ k : Fin st.count, ∀ σr : Fin (r + 1) → Fin d,
      (st.tensors k *ᵥ (MPSChain.cons head tail).evalVec σr) 0 =
        target (Fin.append (st.strings k) σr))
    (p : Fin st.count × Fin d) :
    let B := st.tensors p.1 * head p.2
    (∀ σ' : Fin r → Fin d,
      (B *ᵥ tail.evalVec σ') 0 =
        target (fun i ↦ Fin.append (Fin.snoc (st.strings p.1) p.2) σ' (i.cast (by omega)))) ∧
    (Matrix.trace (B * Bᴴ)).re =
      ∑ σ' : Fin r → Fin d,
        ‖target (fun i ↦ Fin.append (Fin.snoc (st.strings p.1) p.2) σ'
          (i.cast (by omega)))‖ ^ 2 := by
  dsimp only
  set B : Matrix (Fin 1) (Fin bR) ℂ := st.tensors p.1 * head p.2
  have hB_eval : ∀ σ' : Fin r → Fin d,
      (B *ᵥ tail.evalVec σ') 0 =
        target (fun i ↦ Fin.append (Fin.snoc (st.strings p.1) p.2) σ' (i.cast (by omega))) := by
    intro σ'
    rw [fin_append_snoc_eq, ← hEx p.1 (Fin.cons p.2 σ')]
    simp only [B, ← Matrix.mulVec_mulVec]
    congr 1
  refine ⟨hB_eval, ?_⟩
  have hre_tr : (Matrix.trace (B * Bᴴ)).re = ∑ k : Fin bR, ‖B 0 k‖ ^ 2 := by
    rw [show (Matrix.trace (B * Bᴴ)).re = RCLike.re (Matrix.trace (B * Bᴴ)) from rfl,
      Matrix.re_trace_mul_conjTranspose_self, Fin.sum_univ_one]
  rw [hre_tr]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_sum]
  have hsum :
      ∑ σ' : Fin r → Fin d,
          ((‖target (fun i ↦ Fin.append (Fin.snoc (st.strings p.1) p.2) σ'
            (i.cast (by omega)))‖ ^ 2 : ℝ) : ℂ) =
        ∑ k : Fin bR, B 0 k * star (B 0 k) := by
    have hterm :
        ∀ σ' : Fin r → Fin d,
          ((‖target (fun i ↦ Fin.append (Fin.snoc (st.strings p.1) p.2) σ'
            (i.cast (by omega)))‖ ^ 2 : ℝ) : ℂ) =
            dotProduct (B 0) (tail.evalVec σ') * star (dotProduct (B 0) (tail.evalVec σ')) := by
      intro σ'
      rw [← hB_eval σ', Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rfl
    simp_rw [hterm]
    exact sum_dotProduct_mul_star_of_orthonormal tail.evalVec
      (tail.sum_evalVec_mul_star hIso) (B 0) (B 0)
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma topKSweep_exact_and_support (K : ℕ) :
    ∀ {len r d bL : ℕ} (rem : MPSChain d r bL),
      rem.TailRightIsometric →
      ∀ (st : MPSTopKState len d bL)
        (target : (Fin (len + r) → Fin d) → ℂ),
      (∀ k : Fin st.count, ∀ σr : Fin r → Fin d,
        (st.tensors k *ᵥ rem.evalVec σr) 0 = target (Fin.append (st.strings k) σr)) →
      Function.Injective st.strings →
      (r = 0 → ∀ k : Fin st.count,
        st.probs k = ∑ σr : Fin r → Fin d, ‖target (Fin.append (st.strings k) σr)‖ ^ 2) →
      (∀ m, (topKSweep K rem st).probs m = ‖target ((topKSweep K rem st).strings m)‖ ^ 2) ∧
      Function.Injective (topKSweep K rem st).strings ∧
      ((Finset.univ.filter fun τ : Fin (len + r) → Fin d ↦ 0 < ‖target τ‖ ^ 2).card ≤ K →
        (∀ τ : Fin (len + r) → Fin d, 0 < ‖target τ‖ ^ 2 →
          ∃ k : Fin st.count, st.strings k = fun i : Fin len ↦ τ (Fin.castAdd r i)) →
        ∀ τ : Fin (len + r) → Fin d, 0 < ‖target τ‖ ^ 2 →
          ∃ m, (topKSweep K rem st).strings m = τ)
  | len, 0, d, 1, .nil, _, st, target, _, hInj, hProb => by
    refine ⟨?_, hInj, ?_⟩
    · intro m
      change st.probs m = ‖target (st.strings m)‖ ^ 2
      rw [hProb rfl m, Fintype.sum_unique]
      congr 3
      funext i
      exact Fin.append_left (st.strings m) _ i
    · intro _ hCov τ hτ
      obtain ⟨k, hk⟩ := hCov τ hτ
      refine ⟨k, ?_⟩
      change st.strings k = τ
      rw [hk]
      funext i
      rfl
  | len, r + 1, d, bL, .cons head tail, hIso, st, target, hEx, hInj, _ => by
    classical
    have hTailIso : tail.IsAllRightIsometric := hIso
    have hTailIsoStep : tail.TailRightIsometric := by
      cases tail with
      | nil => trivial
      | cons _ t0 => exact hTailIso.2
    let st1 := topKStep K st head
    let target' : (Fin ((len + 1) + r) → Fin d) → ℂ :=
      fun τ ↦ target (fun i ↦ τ (i.cast (by omega)))
    let score : Fin st.count × Fin d → ℝ :=
      fun p ↦ (Matrix.trace ((st.tensors p.1 * head p.2) * (st.tensors p.1 * head p.2)ᴴ)).re
    have hStepAll := fun p ↦ topKStep_score_eq head tail hTailIso st target hEx p
    have hst1_ex : ∀ m : Fin st1.count, ∀ σ' : Fin r → Fin d,
        (st1.tensors m *ᵥ tail.evalVec σ') 0 = target' (Fin.append (st1.strings m) σ') :=
      fun m σ' ↦ (hStepAll (topKFun K score m)).1 σ'
    have hst1_inj : Function.Injective st1.strings := by
      intro m₁ m₂ heq
      have hfst : st.strings (topKFun K score m₁).1 = st.strings (topKFun K score m₂).1 := by
        funext i
        have h := congr_fun heq i.castSucc
        simp only [st1, topKStep, Fin.snoc_castSucc] at h
        exact h
      have hsnd : (topKFun K score m₁).2 = (topKFun K score m₂).2 := by
        have h := congr_fun heq (Fin.last len)
        simp only [st1, topKStep, Fin.snoc_last] at h
        exact h
      exact topKFun_injective K score (Prod.ext (hInj hfst) hsnd)
    have hst1_prob : ∀ m : Fin st1.count,
        st1.probs m = ∑ σ' : Fin r → Fin d, ‖target' (Fin.append (st1.strings m) σ')‖ ^ 2 :=
      fun m ↦ (hStepAll (topKFun K score m)).2
    have hih := topKSweep_exact_and_support K tail hTailIsoStep st1 target' hst1_ex hst1_inj
      (fun _ ↦ hst1_prob)
    refine ⟨?_, ?_, ?_⟩
    · intro m
      change (topKSweep K tail st1).probs m =
        ‖target (fun i ↦ (topKSweep K tail st1).strings m (i.cast (by omega)))‖ ^ 2
      exact hih.1 m
    · intro m₁ m₂ heq
      apply hih.2.1
      funext i
      have := congr_fun heq (i.cast (by omega))
      simpa [topKSweep] using this
    · intro hSupp hCov τ hτ
      have hSupp' : (Finset.univ.filter fun τ' : Fin ((len + 1) + r) → Fin d ↦
          0 < ‖target' τ'‖ ^ 2).card ≤ K := by
        have hcard_eq :
            (Finset.univ.filter fun τ' : Fin ((len + 1) + r) → Fin d ↦
              0 < ‖target' τ'‖ ^ 2).card =
            (Finset.univ.filter fun τ0 : Fin (len + (r + 1)) → Fin d ↦
              0 < ‖target τ0‖ ^ 2).card := by
          refine Finset.card_bij (fun τ' _ ↦ fun i ↦ τ' (i.cast (by omega))) ?_ ?_ ?_
          · intro τ' hτ'
            rw [Finset.mem_filter] at hτ' ⊢
            exact ⟨Finset.mem_univ _, hτ'.2⟩
          · intro τ₁ _ τ₂ _ heq
            funext i
            have := congr_fun heq (i.cast (by omega))
            simpa using this
          · intro τ0 hτ0
            refine ⟨fun i ↦ τ0 (i.cast (by omega)), ?_, ?_⟩
            · rw [Finset.mem_filter] at hτ0 ⊢
              exact ⟨Finset.mem_univ _, by simpa [target'] using hτ0.2⟩
            · funext i; rfl
        rw [hcard_eq]
        exact hSupp
      have hpos_card :
          (Finset.univ.filter fun p : Fin st.count × Fin d ↦ 0 < score p).card ≤ K := by
        let S' := Finset.univ.filter fun τ' : Fin ((len + 1) + r) → Fin d ↦ 0 < ‖target' τ'‖ ^ 2
        have hle : (Finset.univ.filter fun p : Fin st.count × Fin d ↦ 0 < score p).card ≤
            S'.card := by
          have hex : ∀ p ∈ Finset.univ.filter (fun p : Fin st.count × Fin d ↦ 0 < score p),
              ∃ σ' : Fin r → Fin d,
                Fin.append (Fin.snoc (st.strings p.1) p.2) σ' ∈ S' := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have hsc := (hStepAll p).2
            change score p = _ at hsc
            rw [hsc] at hp
            by_contra hno
            push Not at hno
            have hzero :
                ∑ σ' : Fin r → Fin d,
                    ‖target' (Fin.append (Fin.snoc (st.strings p.1) p.2) σ')‖ ^ 2 = 0 := by
              refine Finset.sum_eq_zero fun σ' _ ↦ ?_
              have hnotmem := hno σ'
              simp only [S', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnotmem
              exact le_antisymm hnotmem (sq_nonneg _)
            linarith [hp.2]
          choose wit hwit using hex
          refine Finset.card_le_card_of_injOn
            (fun p ↦ if hp : p ∈ Finset.univ.filter (fun p : Fin st.count × Fin d ↦ 0 < score p)
              then Fin.append (Fin.snoc (st.strings p.1) p.2) (wit p hp) else fun _ ↦ p.2)
            (fun p hp ↦ by
              dsimp only
              have hp' : p ∈ Finset.univ.filter (fun p : Fin st.count × Fin d ↦ 0 < score p) := hp
              rw [dite_eq_left_of_eq_true (eq_true hp')]
              exact hwit p hp') ?_
          intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have hp₁' : p₁ ∈ Finset.univ.filter (fun p : Fin st.count × Fin d ↦ 0 < score p) := hp₁
          have hp₂' : p₂ ∈ Finset.univ.filter (fun p : Fin st.count × Fin d ↦ 0 < score p) := hp₂
          rw [dite_eq_left_of_eq_true (eq_true hp₁'),
            dite_eq_left_of_eq_true (eq_true hp₂')] at heq
          have hpref :
              (Fin.snoc (st.strings p₁.1) p₁.2 : Fin (len + 1) → Fin d) =
                (Fin.snoc (st.strings p₂.1) p₂.2 : Fin (len + 1) → Fin d) := by
            funext i
            have := congr_fun heq (Fin.castAdd r i)
            simpa [Fin.append_left] using this
          have hfst : st.strings p₁.1 = st.strings p₂.1 := by
            funext i
            have := congr_fun hpref i.castSucc
            simpa [Fin.snoc_castSucc] using this
          have hsnd : p₁.2 = p₂.2 := by
            have := congr_fun hpref (Fin.last len)
            simpa [Fin.snoc_last] using this
          exact Prod.ext (hInj hfst) hsnd
        exact le_trans hle hSupp'
      have hCov1 : ∀ τ' : Fin ((len + 1) + r) → Fin d, 0 < ‖target' τ'‖ ^ 2 →
          ∃ m : Fin st1.count, st1.strings m = fun i : Fin (len + 1) ↦ τ' (Fin.castAdd r i) := by
        intro τ' hτ'
        let τ0 : Fin (len + (r + 1)) → Fin d := fun i ↦ τ' (i.cast (by omega))
        obtain ⟨k, hk⟩ := hCov τ0 hτ'
        let σ₀ : Fin d := τ' (Fin.castAdd r (Fin.last len))
        let σr : Fin r → Fin d := fun j ↦ τ' (Fin.natAdd (len + 1) j)
        have hrec : Fin.append (Fin.snoc (st.strings k) σ₀) σr = τ' := by
          funext i
          refine Fin.addCases (fun i1 ↦ ?_) (fun i2 ↦ ?_) i
          · rw [Fin.append_left]
            refine Fin.lastCases ?_ (fun i' ↦ ?_) i1
            · rw [Fin.snoc_last]
            · rw [Fin.snoc_castSucc, hk]
              rfl
          · rw [Fin.append_right]
        have hscore_pos : 0 < score (k, σ₀) := by
          have hsc := (hStepAll (k, σ₀)).2
          change score (k, σ₀) = _ at hsc
          rw [hsc]
          have hle : ‖target' τ'‖ ^ 2 ≤
              ∑ σ' : Fin r → Fin d,
                ‖target' (Fin.append (Fin.snoc (st.strings k) σ₀) σ')‖ ^ 2 := by
            rw [← hrec]
            exact Finset.single_le_sum
              (f := fun σ' ↦ ‖target' (Fin.append (Fin.snoc (st.strings k) σ₀) σ')‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ σr)
          exact lt_of_lt_of_le hτ' hle
        have hmem : (k, σ₀) ∈ topKList K score := mem_topKList_of_pos hpos_card hscore_pos
        obtain ⟨m, hm⟩ := (mem_topKList_iff_exists_topKFun K score (k, σ₀)).mp hmem
        refine ⟨m, ?_⟩
        change (Fin.snoc (st.strings (topKFun K score m).1) (topKFun K score m).2 :
          Fin (len + 1) → Fin d) = _
        rw [hm]
        funext i
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simp [σ₀]
        · rw [Fin.snoc_castSucc, hk]
          rfl
      let τ' : Fin ((len + 1) + r) → Fin d := fun i ↦ τ (i.cast (by omega))
      have hτ' : 0 < ‖target' τ'‖ ^ 2 := by simpa [target', τ'] using hτ
      obtain ⟨m, hm⟩ := hih.2.2 hSupp' hCov1 τ' hτ'
      refine ⟨m, ?_⟩
      funext i
      change (topKSweep K tail st1).strings m (i.cast (by omega)) = τ i
      rw [hm]
      rfl

/-- **Exactness of Algorithm 2 (`alg:mps_top_K`, lines 267–320)**: on any right-canonical MPS of
length `L + 1`, every configuration returned by `topKRun mps K` is distinct and its computed
probability equals its exact Born probability `|T(s)|²`. -/
theorem topKRun_exact {L d : ℕ} (mps : MPS (L + 1) d) (hCanon : mps.IsRightCanonical) (K : ℕ) :
    (∀ m, (mps.topKRun K).probs m = mps.bornProb ((mps.topKRun K).strings m)) ∧
    Function.Injective (mps.topKRun K).strings := by
  let init : MPSTopKState 0 d 1 :=
    { count := 1
      strings := fun _ i ↦ i.elim0
      probs := fun _ ↦ 1
      tensors := fun _ ↦ 1 }
  let target : (Fin (0 + (L + 1)) → Fin d) → ℂ := fun τ ↦ mps.eval (fun i ↦ τ (i.cast (by omega)))
  have hEx : ∀ k : Fin init.count, ∀ σr : Fin (L + 1) → Fin d,
      (init.tensors k *ᵥ mps.evalVec σr) 0 = target (Fin.append (init.strings k) σr) := by
    intro _ σr
    simp only [init, Matrix.one_mulVec]
    change mps.eval σr = target (Fin.append (fun i : Fin 0 ↦ i.elim0) σr)
    congr 1
    funext i
    simp [Fin.append, Fin.addCases]
  have hInj : Function.Injective init.strings := fun a b _ ↦ Subsingleton.elim a b
  have h := topKSweep_exact_and_support K mps hCanon init target hEx hInj
    (fun h0 ↦ absurd h0 (Nat.succ_ne_zero L))
  refine ⟨fun m ↦ h.1 m, fun m₁ m₂ heq ↦ h.2.1 ?_⟩
  funext i
  have := congr_fun heq (i.cast (by omega))
  simpa [topKRun] using this

/-- **Complete support recovery for Algorithm 2 (`alg:mps_top_K`)**: whenever the number of
configurations with positive Born probability is at most `K`, `topKRun mps K` returns every
configuration in the support of `|T|²`, and the returned probabilities sum to `‖mps.state‖²`. -/
theorem topKRun_recovers_support {L d : ℕ} (mps : MPS (L + 1) d)
    (hCanon : mps.IsRightCanonical) {K : ℕ}
    (hSupp : (Finset.univ.filter fun σ : Fin (L + 1) → Fin d ↦ 0 < mps.bornProb σ).card ≤ K) :
    (∀ σ : Fin (L + 1) → Fin d, 0 < mps.bornProb σ →
      ∃ m, (mps.topKRun K).strings m = σ) ∧
    ∑ m, (mps.topKRun K).probs m = ‖mps.state‖ ^ 2 := by
  classical
  let init : MPSTopKState 0 d 1 :=
    { count := 1
      strings := fun _ i ↦ i.elim0
      probs := fun _ ↦ 1
      tensors := fun _ ↦ 1 }
  let target : (Fin (0 + (L + 1)) → Fin d) → ℂ := fun τ ↦ mps.eval (fun i ↦ τ (i.cast (by omega)))
  have hEx : ∀ k : Fin init.count, ∀ σr : Fin (L + 1) → Fin d,
      (init.tensors k *ᵥ mps.evalVec σr) 0 = target (Fin.append (init.strings k) σr) := by
    intro _ σr
    simp only [init, Matrix.one_mulVec]
    change mps.eval σr = target (Fin.append (fun i : Fin 0 ↦ i.elim0) σr)
    congr 1
    funext i
    simp [Fin.append, Fin.addCases]
  have hInj : Function.Injective init.strings := fun a b _ ↦ Subsingleton.elim a b
  have h := topKSweep_exact_and_support K mps hCanon init target hEx hInj
    (fun h0 ↦ absurd h0 (Nat.succ_ne_zero L))
  have hSupp0 : (Finset.univ.filter fun τ : Fin (0 + (L + 1)) → Fin d ↦
      0 < ‖target τ‖ ^ 2).card ≤ K := by
    have hcard :
        (Finset.univ.filter fun τ : Fin (0 + (L + 1)) → Fin d ↦ 0 < ‖target τ‖ ^ 2).card =
        (Finset.univ.filter fun σ : Fin (L + 1) → Fin d ↦ 0 < mps.bornProb σ).card := by
      refine Finset.card_bij (fun τ _ ↦ fun i ↦ τ (i.cast (by omega))) ?_ ?_ ?_
      · intro τ hτ
        rw [Finset.mem_filter] at hτ ⊢
        exact ⟨Finset.mem_univ _, hτ.2⟩
      · intro τ₁ _ τ₂ _ heq
        funext i
        have := congr_fun heq (i.cast (by omega))
        simpa using this
      · intro σ hσ
        refine ⟨fun i ↦ σ (i.cast (by omega)), ?_, ?_⟩
        · rw [Finset.mem_filter] at hσ ⊢
          exact ⟨Finset.mem_univ _, hσ.2⟩
        · funext i; rfl
    rw [hcard]
    exact hSupp
  have hCov0 : ∀ τ : Fin (0 + (L + 1)) → Fin d, 0 < ‖target τ‖ ^ 2 →
      ∃ k : Fin init.count, init.strings k = fun i : Fin 0 ↦ τ (Fin.castAdd (L + 1) i) :=
    fun _ _ ↦ ⟨0, funext fun i ↦ i.elim0⟩
  have hRec : ∀ σ : Fin (L + 1) → Fin d, 0 < mps.bornProb σ →
      ∃ m, (mps.topKRun K).strings m = σ := by
    intro σ hσ
    let τ : Fin (0 + (L + 1)) → Fin d := fun i ↦ σ (i.cast (by omega))
    obtain ⟨m, hm⟩ := h.2.2 hSupp0 hCov0 τ hσ
    refine ⟨m, ?_⟩
    funext i
    change (topKSweep K mps init).strings m (i.cast (by omega)) = σ i
    rw [hm]
    rfl
  refine ⟨hRec, ?_⟩
  have hex := mps.topKRun_exact hCanon K
  simp_rw [hex.1]
  rw [EuclideanSpace.norm_sq_eq]
  have hsum_img :
      ∑ m, mps.bornProb ((mps.topKRun K).strings m) =
        ∑ σ ∈ Finset.univ.image (mps.topKRun K).strings, mps.bornProb σ := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ hex.2 hab)]
  rw [hsum_img]
  refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnotmem ↦ ?_
  by_contra hne
  have hpos : 0 < mps.bornProb σ := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
  obtain ⟨m, hm⟩ := hRec σ hpos
  exact hnotmem (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)

/-! ### Formalization-Note Counterexamples for Algorithms 1 and 2 -/

/-- Counterexample showing that the literal conditional assignment `p_i ← p(s_i | s₁ … s_{i-1})`
in Algorithm 1 (`main.tex`, lines 223, 226) disagrees with the joint
sample probability `|T(s)|²` (witnessed by the normalized 2-qubit product state `|+⟩ ⊗ |+⟩`, where
`p(s₂ | s₁) = 1/2 ≠ 1/4 = |T(s₁, s₂)|²`). -/
theorem alg1_conditional_prob_ne_joint_counterexample :
    ∃ (mps : MPS 2 2) (_ : mps.IsRightCanonical) (_ : ‖mps.state‖ = 1) (s : Fin 2 → Fin 2),
      0 < mps.centerMarginal (s 0) ∧
      (mps.condStep (s 0)).centerMarginal (s 1) ≠ mps.bornProb s := by
  let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hsq : ‖invSqrt2‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [invSqrt2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let siteMat : Fin 2 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ invSqrt2
  let mps : MPS 2 2 := .cons siteMat (.cons siteMat .nil)
  have hCanon : mps.IsRightCanonical := by
    refine ⟨?_, trivial⟩
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Fin.sum_univ_two, Fin.sum_univ_one, siteMat, Matrix.of_apply]
    have hmul : invSqrt2 * star invSqrt2 = ((1 / 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hsq]
    rw [hmul]
    norm_num
  have hcenter : ∀ σ₀ : Fin 2, mps.centerMarginal σ₀ = 1 / 2 := by
    intro σ₀
    rw [centerMarginal_eq_sum_sq, Fin.sum_univ_one]
    exact hsq
  have hNorm : ‖mps.state‖ = 1 := by
    have hsq1 : ‖mps.state‖ ^ 2 = 1 := by
      rw [mps.norm_sq_eq_center hCanon, Fin.sum_univ_two, hcenter 0, hcenter 1]
      norm_num
    nlinarith [norm_nonneg mps.state]
  refine ⟨mps, hCanon, hNorm, (fun _ ↦ 0), ?_, ?_⟩
  · rw [hcenter 0]; norm_num
  · have hborn : mps.bornProb (fun _ ↦ 0) = 1 / 4 := by
      rw [bornProb]
      have heval : mps.eval (fun _ ↦ 0) = invSqrt2 * invSqrt2 := by
        simp [eval, MPSChain.evalVec, mps, siteMat, Matrix.mulVec, dotProduct]
      rw [heval, norm_mul, mul_pow, hsq]
      norm_num
    have hcond : (mps.condStep 0).centerMarginal 0 = 1 / 2 := by
      rw [mps.condStep_marginal_eq hCanon (by rw [hcenter 0]; norm_num) 0, hcenter 0]
      have hsum : ∑ σ'' : Fin 0 → Fin 2, mps.bornProb (Fin.cons 0 (Fin.cons 0 σ'')) = 1 / 4 := by
        rw [Fintype.sum_unique, ← hborn]
        congr 1
        funext i
        fin_cases i <;> rfl
      rw [hsum]
      norm_num
    rw [hcond, hborn]
    norm_num

/-- Counterexample showing that the literal double-multiplication probability update
`p₂(m) = p₁(k^(m)) * p(k^(m), σ₂^(m))` in Algorithm 2 (`main.tex`,
lines 282, 313) disagrees with the true joint probability `|T(s₁, s₂)|²` when `S₁` is formed by
unnormalized projection (lines 245, 308): on the 2-qubit GHZ state `(|00⟩ + |11⟩) / √2`,
`p₁(0) = 1/2` and the unnormalized trace `p(0, 0) = 1/2`, so `p₁(0) * p(0, 0) = 1/4 ≠ 1/2`. -/
theorem alg2_double_mul_prob_counterexample :
    ∃ (B0 : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ) (Q1 : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ),
      let mps : MPS 2 2 := .cons B0 (.cons Q1 .nil)
      mps.IsRightCanonical ∧ ‖mps.state‖ = 1 ∧
      let p1 := mps.centerMarginal 0
      let B2 := B0 0 * Q1 0
      let p2_trace := (Matrix.trace (B2 * B2ᴴ)).re
      p2_trace = mps.bornProb (fun _ ↦ 0) ∧ p1 * p2_trace ≠ mps.bornProb (fun _ ↦ 0) := by
  let invSqrt2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have hsq : ‖invSqrt2‖ ^ 2 = (1 / 2 : ℝ) := by
    simp only [invSqrt2, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  let B0 : Fin 2 → Matrix (Fin 1) (Fin 2) ℂ :=
    fun σ ↦ Matrix.of fun _ k ↦ if k = σ then invSqrt2 else 0
  let Q1 : Fin 2 → Matrix (Fin 2) (Fin 1) ℂ :=
    fun σ ↦ Matrix.of fun k _ ↦ if k = σ then 1 else 0
  let mps : MPS 2 2 := .cons B0 (.cons Q1 .nil)
  have hCanon : mps.IsRightCanonical := by
    refine ⟨?_, trivial⟩
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Q1]
  have hcenter : ∀ σ₀ : Fin 2, mps.centerMarginal σ₀ = 1 / 2 := by
    intro σ₀
    rw [centerMarginal_eq_sum_sq]
    fin_cases σ₀ <;> simp [Fin.sum_univ_two, B0, hsq]
  have hNorm : ‖mps.state‖ = 1 := by
    have hsq1 : ‖mps.state‖ ^ 2 = 1 := by
      rw [mps.norm_sq_eq_center hCanon, Fin.sum_univ_two, hcenter 0, hcenter 1]
      norm_num
    nlinarith [norm_nonneg mps.state]
  refine ⟨B0, Q1, hCanon, hNorm, ?_⟩
  dsimp only
  have hborn : mps.bornProb (fun _ ↦ 0) = 1 / 2 := by
    rw [bornProb]
    have heval : mps.eval (fun _ ↦ 0) = invSqrt2 := by
      simp [eval, MPSChain.evalVec, mps, B0, Q1, Matrix.mulVec, dotProduct]
    rw [heval, hsq]
  have hp2 : (Matrix.trace ((B0 0 * Q1 0) * (B0 0 * Q1 0)ᴴ)).re = 1 / 2 := by
    rw [show (Matrix.trace ((B0 0 * Q1 0) * (B0 0 * Q1 0)ᴴ)).re =
        RCLike.re (Matrix.trace ((B0 0 * Q1 0) * (B0 0 * Q1 0)ᴴ)) from rfl,
      Matrix.re_trace_mul_conjTranspose_self]
    simp [Matrix.mul_apply, B0, Q1, hsq]
  rw [hborn, hp2, hcenter 0]
  exact ⟨rfl, by norm_num⟩

end MPSChain

end Papers.arxiv_2602_02245

end
