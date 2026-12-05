module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Polemitis, Nicholas Christakis,
   Dimitris Drikakis, "Exact Finite-Horizon Memory, Conditioning, and Dissipative Decay in
   Coarse Upwind Finite-Volume Prediction", arXiv:2608.08633, https://arxiv.org/abs/2608.08633.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08633.Defs
import Mathlib.Tactic

/-!
# General One-Step Finite-Volume Flux Closure

Formalizes Section 2 (`\label{sec:fv_closure}`, Proposition `prop:flux-closure`) and the
one-step flux-closure verification identity of Section 7.6 of Polemitis, Christakis, and Drikakis
(`arXiv:2608.08633`) under standard Lean axioms, inside `namespace Papers.arxiv_2608_08633`.

## Main declarations

- `parentBlock`, `parentWidth`, `weightedParentAvg`: general contiguous parent-cell partition
  and width-weighted restriction $R$ on non-uniform fine cell widths $h_i > 0$.
- `parentWidth_pos`: positivity $H_K > 0$ under strictly monotone parent boundaries.
- `weightedInterval_conservative_update`, `weightedInterval_avg_conservative_update`:
  contiguous-interval telescoping identity for conservative finite-volume updates.
- `realized_flux_one_step_closure`: periodic one-step closure (`prop:flux-closure`),
  $(RU^{n+1})_K = (RU^n)_K - (Q_K - Q_{K-1}) / H_K$.
- `uniformBounds`, `weightedParentAvg_uniform_eq_parentAvg`, `uniform_upwind_flux_closure_eq`:
  specialization to the uniform periodic grid $N = Pr$, recovering `parentAvg_upwindOp_succ`.

## Source correspondence

- `sn-article.tex`, Section 2 (`\label{sec:fv_closure}`,
  lines 396–456, `prop:flux-closure`) and Section 7.6 (lines 2160–2171).

## Formalization Notes

None for Section 2 or Section 7.6; see `README.md`.
-/

public section

namespace Papers.arxiv_2608_08633

section ParentPartition

/-- Contiguous block of fine cells `i : Fin N` belonging to parent cell `K : Fin P`,
defined by `bounds K.castSucc ≤ i.1 ∧ i.1 < bounds K.succ`. -/
def parentBlock (N P : ℕ) (bounds : Fin (P + 1) → ℕ) (K : Fin P) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ bounds K.castSucc ≤ i.1 ∧ i.1 < bounds K.succ

/-- Definitional unfolding of `parentBlock`. -/
theorem parentBlock_def (N P : ℕ) (bounds : Fin (P + 1) → ℕ) :
    parentBlock N P bounds = fun K ↦
      Finset.univ.filter fun i : Fin N ↦ bounds K.castSucc ≤ i.1 ∧ i.1 < bounds K.succ := by
  rfl

/-- Membership characterization for `parentBlock`. -/
@[simp, grind =]
theorem mem_parentBlock {N P : ℕ} (bounds : Fin (P + 1) → ℕ) (K : Fin P) (i : Fin N) :
    i ∈ parentBlock N P bounds K ↔ bounds K.castSucc ≤ i.1 ∧ i.1 < bounds K.succ := by
  rw [parentBlock_def]
  simp

/-- Total width $H_K = \sum_{i \subset K} h_i$ of parent cell `K : Fin P`. -/
noncomputable def parentWidth {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ)
    (K : Fin P) : ℝ :=
  ∑ i ∈ parentBlock N P bounds K, h i

/-- Definitional unfolding of `parentWidth`. -/
theorem parentWidth_def {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ) :
    parentWidth h bounds = fun K ↦ ∑ i ∈ parentBlock N P bounds K, h i := by
  rfl

/-- Coordinatewise evaluation of `parentWidth`. -/
theorem parentWidth_apply {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ) (K : Fin P) :
    parentWidth h bounds K = ∑ i ∈ parentBlock N P bounds K, h i := by
  rfl

/-- Every parent cell has strictly positive width `H_K > 0` when fine widths are positive,
parent boundaries are strictly monotone, and `bounds (Fin.last P) ≤ N`. -/
theorem parentWidth_pos {N P : ℕ} {h : Fin N → ℝ} {bounds : Fin (P + 1) → ℕ}
    (hpos : ∀ i : Fin N, 0 < h i) (hmono : StrictMono bounds)
    (hN : bounds (Fin.last P) ≤ N) (K : Fin P) :
    0 < parentWidth h bounds K := by
  have hlt_b : bounds K.castSucc < bounds K.succ := hmono K.castSucc_lt_succ
  have hle_b : bounds K.succ ≤ bounds (Fin.last P) :=
    hmono.monotone (show K.1 + 1 ≤ P from K.isLt)
  let i0 : Fin N := ⟨bounds K.castSucc, lt_of_lt_of_le (lt_of_lt_of_le hlt_b hle_b) hN⟩
  have hi0 : i0 ∈ parentBlock N P bounds K := (mem_parentBlock bounds K i0).mpr ⟨le_rfl, hlt_b⟩
  rw [parentWidth_apply]
  exact Finset.sum_pos (fun i _ ↦ hpos i) ⟨i0, hi0⟩

/-- Width-weighted parent restriction $(R U)_K = H_K^{-1} \sum_{i \subset K} h_i U_i$. -/
noncomputable def weightedParentAvg {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ)
    (U : EuclideanSpace ℝ (Fin N)) (K : Fin P) : ℝ :=
  (parentWidth h bounds K)⁻¹ * ∑ i ∈ parentBlock N P bounds K, h i * U.ofLp i

/-- Definitional unfolding of `weightedParentAvg`. -/
theorem weightedParentAvg_def {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ)
    (U : EuclideanSpace ℝ (Fin N)) :
    weightedParentAvg h bounds U = fun K ↦
      (parentWidth h bounds K)⁻¹ * ∑ i ∈ parentBlock N P bounds K, h i * U.ofLp i := by
  rfl

/-- Coordinatewise evaluation of `weightedParentAvg`. -/
@[simp, grind =]
theorem weightedParentAvg_apply {N P : ℕ} (h : Fin N → ℝ) (bounds : Fin (P + 1) → ℕ)
    (U : EuclideanSpace ℝ (Fin N)) (K : Fin P) :
    weightedParentAvg h bounds U K =
      (parentWidth h bounds K)⁻¹ * ∑ i ∈ parentBlock N P bounds K, h i * U.ofLp i := by
  rfl

/-- Parent blocks are pairwise disjoint whenever `bounds` is strictly monotone. -/
theorem parentBlock_disjoint {N P : ℕ} {bounds : Fin (P + 1) → ℕ}
    (hmono : StrictMono bounds) {K L : Fin P} (hKL : K ≠ L) :
    Disjoint (parentBlock N P bounds K) (parentBlock N P bounds L) := by
  rw [Finset.disjoint_left]
  intro i hiK hiL
  rw [mem_parentBlock] at hiK hiL
  rcases lt_or_gt_of_ne hKL with hlt | hgt
  · have hb : bounds K.succ ≤ bounds L.castSucc :=
      hmono.monotone (show K.1 + 1 ≤ L.1 from hlt)
    omega
  · have hb : bounds L.succ ≤ bounds K.castSucc :=
      hmono.monotone (show L.1 + 1 ≤ K.1 from hgt)
    omega

/-- Parent blocks cover all fine cells `Fin N` when `bounds 0 = 0` and
`bounds (Fin.last P) = N`. -/
theorem biUnion_parentBlock {N P : ℕ} {bounds : Fin (P + 1) → ℕ}
    (h0 : bounds 0 = 0) (hN : bounds (Fin.last P) = N) :
    Finset.univ.biUnion (parentBlock N P bounds) = (Finset.univ : Finset (Fin N)) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, mem_parentBlock]
  have hmem : ∀ n : ℕ, ∀ hn : n ≤ P, i.1 < bounds ⟨n, Nat.lt_succ_of_le hn⟩ →
      ∃ K : Fin P, bounds K.castSucc ≤ i.1 ∧ i.1 < bounds K.succ := by
    intro n
    induction n with
    | zero =>
      intro _ hlt
      have hz : (⟨0, Nat.lt_succ_of_le (Nat.zero_le P)⟩ : Fin (P + 1)) = 0 := rfl
      rw [hz, h0] at hlt
      exact False.elim (Nat.not_lt_zero _ hlt)
    | succ m ih =>
      intro hm hlt
      let K : Fin P := ⟨m, hm⟩
      by_cases hle : bounds K.castSucc ≤ i.1
      · exact ⟨K, hle, hlt⟩
      · exact ih (Nat.le_of_lt hm) (Nat.lt_of_not_ge hle)
  exact hmem P le_rfl (hN.symm ▸ i.isLt)

end ParentPartition

section FluxClosure

private theorem sum_Ico_sub_flux {a b : ℕ} (hab : a ≤ b) (Phi : ℕ → ℝ) :
    ∑ k ∈ Finset.Ico a b, (Phi (k + 1) - Phi k) = Phi b - Phi a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih => rw [Finset.sum_Ico_succ_top hm, ih]; ring

private theorem sum_filter_sub_flux {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) (Phi : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b),
      (Phi (i.1 + 1) - Phi i.1) = Phi b - Phi a := by
  have hbij :
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b),
        (Phi (i.1 + 1) - Phi i.1) =
      ∑ k ∈ Finset.Ico a b, (Phi (k + 1) - Phi k) := by
    refine Finset.sum_bij (fun i _ ↦ i.1)
      (fun _ hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ ↦ Fin.ext) ?_ (fun _ _ ↦ rfl)
    intro k hk
    rw [Finset.mem_Ico] at hk
    exact ⟨⟨k, lt_of_lt_of_le hk.2 hbN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩
  rw [hbij]
  exact sum_Ico_sub_flux hab Phi

/-- Contiguous-interval conservative fine update identity: multiplying
$U_i^{n+1} = U_i^n - (\Phi_{i+1/2} - \Phi_{i-1/2}) / h_i$ by $h_i$ and summing over
$a \le i < b$ telescopes internal fluxes, leaving only $\Phi_b - \Phi_a$. -/
theorem weightedInterval_conservative_update {N a b : ℕ} (hab : a < b) (hbN : b ≤ N)
    {h : Fin N → ℝ} (hpos : ∀ i : Fin N, 0 < h i)
    {U0 U1 : Fin N → ℝ} {Phi : ℕ → ℝ}
    (hstep : ∀ i : Fin N, U1 i = U0 i - (Phi (i.1 + 1) - Phi i.1) / h i) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b), h i * U1 i =
      (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b), h i * U0 i) -
        (Phi b - Phi a) := by
  have hterm : ∀ i : Fin N, h i * U1 i = h i * U0 i - (Phi (i.1 + 1) - Phi i.1) := by
    intro i; rw [hstep i, mul_sub, mul_div_cancel₀ _ (hpos i).ne']
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, sum_filter_sub_flux hab.le hbN Phi]

/-- Divided contiguous-interval conservative update identity for `a < b ≤ N` and `h > 0`. -/
theorem weightedInterval_avg_conservative_update {N a b : ℕ} (hab : a < b) (hbN : b ≤ N)
    {h : Fin N → ℝ} (hpos : ∀ i : Fin N, 0 < h i)
    {U0 U1 : Fin N → ℝ} {Phi : ℕ → ℝ}
    (hstep : ∀ i : Fin N, U1 i = U0 i - (Phi (i.1 + 1) - Phi i.1) / h i) :
    let H := ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b), h i
    H⁻¹ * ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b), h i * U1 i =
      H⁻¹ * (∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ a ≤ i.1 ∧ i.1 < b), h i * U0 i) -
        (Phi b - Phi a) / H := by
  intro H
  rw [weightedInterval_conservative_update hab hbN hpos hstep, mul_sub, div_eq_inv_mul]

private theorem pred_zero_succ_eq_last {P : ℕ} [NeZero P] :
    ((0 - 1 : Fin P).succ : Fin (P + 1)) = Fin.last P := by
  have hP : 0 < P := NeZero.pos P
  have hval : ((0 - 1 : Fin P) : ℕ) = P - 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP) with hP1 | hPgt
    · have hlt := (0 - 1 : Fin P).isLt; omega
    · rw [zero_sub, Fin.val_neg', Fin.val_one' (n := P), Nat.mod_eq_of_lt hPgt]
      exact Nat.mod_eq_of_lt (Nat.sub_lt hP Nat.one_pos)
  exact Fin.ext (by change ((0 - 1 : Fin P) : ℕ) + 1 = P; rw [hval, Nat.sub_add_cancel hP])

private theorem pred_succ_eq_castSucc {P : ℕ} [NeZero P] {K : Fin P} (hK : K ≠ 0) :
    (K - 1).succ = K.castSucc := by
  have hKpos : 0 < (K : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hK)
  have hval : ((K - 1 : Fin P) : ℕ) = K.1 - 1 := Fin.val_sub_one_of_ne_zero hK
  exact Fin.ext (by change ((K - 1 : Fin P) : ℕ) + 1 = K.1; rw [hval, Nat.sub_add_cancel hKpos])

/-- Proposition `prop:flux-closure` (Realized-flux one-step closure): on a periodic partition
into contiguous parent cells with `bounds 0 = 0`, `bounds (Fin.last P) = N`, `StrictMono bounds`,
positive fine widths `h i > 0`, and periodic realized fluxes `Phi N = Phi 0`, every conservative
fine finite-volume step closes exactly at the parent level in terms of the parent interface
fluxes `Q K = Phi (bounds K.succ)`. -/
theorem realized_flux_one_step_closure {N P : ℕ} [NeZero P]
    {h : Fin N → ℝ} {bounds : Fin (P + 1) → ℕ}
    (h0 : bounds 0 = 0) (hN : bounds (Fin.last P) = N) (hmono : StrictMono bounds)
    (hpos : ∀ i : Fin N, 0 < h i)
    {U0 U1 : EuclideanSpace ℝ (Fin N)} {Phi : ℕ → ℝ}
    (hstep : ∀ i : Fin N, U1.ofLp i = U0.ofLp i - (Phi (i.1 + 1) - Phi i.1) / h i)
    (hper : Phi N = Phi 0) :
    let Q : Fin P → ℝ := fun K ↦ Phi (bounds K.succ)
    ∀ K : Fin P,
      weightedParentAvg h bounds U1 K =
        weightedParentAvg h bounds U0 K - (Q K - Q (K - 1)) / parentWidth h bounds K := by
  intro Q K
  have hab : bounds K.castSucc < bounds K.succ := hmono K.castSucc_lt_succ
  have hbN : bounds K.succ ≤ N := hN ▸ hmono.monotone (show K.1 + 1 ≤ P from K.isLt)
  have havg := weightedInterval_avg_conservative_update hab hbN hpos hstep
  dsimp only at havg
  have hQ_left : Phi (bounds K.castSucc) = Q (K - 1) := by
    by_cases hK : K = 0
    · subst hK
      have hcast0 : (0 : Fin P).castSucc = (0 : Fin (P + 1)) := rfl
      rw [hcast0, h0]
      dsimp only [Q]
      rw [pred_zero_succ_eq_last, hN, hper]
    · dsimp only [Q]
      rw [pred_succ_eq_castSucc hK]
  rw [weightedParentAvg_apply, weightedParentAvg_apply, parentWidth_apply]
  change (∑ i ∈ parentBlock N P bounds K, h i)⁻¹ *
      ∑ i ∈ parentBlock N P bounds K, h i * U1.ofLp i =
    (∑ i ∈ parentBlock N P bounds K, h i)⁻¹ *
      ∑ i ∈ parentBlock N P bounds K, h i * U0.ofLp i -
      (Q K - Q (K - 1)) / ∑ i ∈ parentBlock N P bounds K, h i
  rw [parentBlock_def]
  dsimp only
  rw [havg, ← hQ_left]

end FluxClosure

section UniformSpecialization

/-- Uniform parent-cell boundary indices `K ↦ K.1 * r` on `Fin (P + 1)`. -/
def uniformBounds (P r : ℕ) (K : Fin (P + 1)) : ℕ := K.1 * r

/-- Definitional unfolding of `uniformBounds`. -/
theorem uniformBounds_def (P r : ℕ) :
    uniformBounds P r = fun K : Fin (P + 1) ↦ K.1 * r := by
  rfl

/-- Coordinatewise formula for `uniformBounds`. -/
@[simp, grind =]
theorem uniformBounds_apply (P r : ℕ) (K : Fin (P + 1)) :
    uniformBounds P r K = K.1 * r := by
  rfl

/-- Uniform boundary index at `0` equals `0`. -/
theorem uniformBounds_zero (P r : ℕ) : uniformBounds P r 0 = 0 := by simp

/-- Uniform boundary index at `Fin.last P` equals `P * r`. -/
theorem uniformBounds_last (P r : ℕ) : uniformBounds P r (Fin.last P) = P * r := by simp

/-- Uniform boundary indices are strictly monotone whenever `r > 0`. -/
theorem uniformBounds_strictMono (P r : ℕ) [NeZero r] : StrictMono (uniformBounds P r) := by
  intro a b hab
  simp only [uniformBounds_apply]
  exact Nat.mul_lt_mul_of_pos_right hab (NeZero.pos r)

private theorem sum_parentBlock_uniform {P r : ℕ} (K : Fin P) (f : Fin (P * r) → ℝ) :
    ∑ i ∈ parentBlock (P * r) P (uniformBounds P r) K, f i =
      ∑ j : Fin r, f (finProdFinEquiv (K, j)) := by
  symm
  refine Finset.sum_bij (fun j _ ↦ finProdFinEquiv (K, j)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro j _
    rw [mem_parentBlock, uniformBounds_apply, uniformBounds_apply]
    change K.1 * r ≤ j.1 + r * K.1 ∧ j.1 + r * K.1 < (K.1 + 1) * r
    have hj := j.isLt
    constructor <;> nlinarith
  · intro j1 _ j2 _ heq
    exact (Prod.ext_iff.mp (finProdFinEquiv.injective heq)).2
  · intro i hi
    rw [mem_parentBlock, uniformBounds_apply, uniformBounds_apply] at hi
    obtain ⟨hlo, hhi⟩ := hi
    change K.1 * r ≤ i.1 at hlo
    change i.1 < (K.1 + 1) * r at hhi
    let p := finProdFinEquiv.symm i
    have hp_eq : finProdFinEquiv p = i := finProdFinEquiv.apply_symm_apply i
    have hp_val : p.2.1 + r * p.1.1 = i.1 := congrArg Fin.val hp_eq
    have hp1 : p.1 = K := by
      apply Fin.ext
      have hp2 := p.2.isLt
      nlinarith
    exact ⟨p.2, Finset.mem_univ _, by rw [← hp1, hp_eq]⟩

/-- On the uniform grid `N = P * r` with unit fine widths `h ≡ 1`, `weightedParentAvg`
coincides coordinatewise with `parentAvg P r`. -/
theorem weightedParentAvg_uniform_eq_parentAvg (P r : ℕ) (U : EuclideanSpace ℝ (Fin (P * r)))
    (K : Fin P) :
    weightedParentAvg (fun _ ↦ (1 : ℝ)) (uniformBounds P r) U K = (parentAvg P r U).ofLp K := by
  rw [weightedParentAvg_apply, parentAvg_apply, parentWidth_apply]
  have hwidth : ∑ i ∈ parentBlock (P * r) P (uniformBounds P r) K, (1 : ℝ) = (r : ℝ) := by
    rw [sum_parentBlock_uniform K (fun _ ↦ (1 : ℝ))]
    simp
  have hsum : ∑ i ∈ parentBlock (P * r) P (uniformBounds P r) K, (1 : ℝ) * U.ofLp i =
      ∑ j : Fin r, U.ofLp (finProdFinEquiv (K, j)) := by
    simp_rw [one_mul]
    exact sum_parentBlock_uniform K (fun i ↦ U.ofLp i)
  rw [hwidth, hsum]

private theorem finProdFinEquiv_last_add_one (P r : ℕ) [NeZero P] [NeZero r] (K : Fin P) :
    finProdFinEquiv (K, ⟨r - 1, Nat.sub_lt (NeZero.pos r) Nat.one_pos⟩) + 1 =
      Fin.ofNat (P * r) ((K.1 + 1) * r) := by
  have hr : 0 < r := NeZero.pos r
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one' (n := P * r)]
  change (r - 1 + r * K.1 + 1 % (P * r)) % (P * r) = ((K.1 + 1) * r) % (P * r)
  have heq : r - 1 + r * K.1 + 1 = (K.1 + 1) * r := by
    calc r - 1 + r * K.1 + 1 = (r - 1 + 1) + r * K.1 := by ring
      _ = r + r * K.1 := by rw [Nat.sub_add_cancel hr]
      _ = (K.1 + 1) * r := by ring
  rw [Nat.add_mod_mod, heq]

/-- Specializing `realized_flux_one_step_closure` to the uniform grid `N = P * r`, `h ≡ 1`,
and upwind flux `Phi (i + 1) = lam * x_i` recovers `parentAvg_upwindOp_succ` at `t = 0`. -/
theorem uniform_upwind_flux_closure_eq (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r (upwindOp (P * r) lam x) =
      parentAvg P r x - (r : ℝ)⁻¹ • periodicDiff P (outflowFlux P r lam 0 x) := by
  let Phi : ℕ → ℝ := fun k ↦ lam * x.ofLp (Fin.ofNat (P * r) k - 1)
  have hofNat_succ : ∀ i : Fin (P * r), Fin.ofNat (P * r) (i.1 + 1) - 1 = i := by
    intro i
    apply eq_of_sub_eq_zero
    have heq : Fin.ofNat (P * r) (i.1 + 1) = i + 1 := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one' (n := P * r)]
      change (i.1 + 1) % (P * r) = (i.1 + 1 % (P * r)) % (P * r)
      simp [Nat.add_mod]
    rw [heq]
    abel
  have hofNat_self : ∀ i : Fin (P * r), Fin.ofNat (P * r) i.1 = i :=
    fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hstep : ∀ i : Fin (P * r),
      (upwindOp (P * r) lam x).ofLp i = x.ofLp i - (Phi (i.1 + 1) - Phi i.1) / (1 : ℝ) := by
    intro i
    rw [upwindOp_apply, div_one]
    dsimp only [Phi]
    rw [hofNat_succ, hofNat_self]
    ring
  have hper : Phi (P * r) = Phi 0 := by
    dsimp only [Phi]
    rw [show Fin.ofNat (P * r) (P * r) = Fin.ofNat (P * r) 0 from Fin.ext (by simp)]
  have hclosure := realized_flux_one_step_closure
    (h0 := uniformBounds_zero P r) (hN := uniformBounds_last P r)
    (hmono := uniformBounds_strictMono P r) (hpos := fun _ ↦ zero_lt_one) hstep hper
  dsimp only at hclosure
  have hflux : ∀ L : Fin P,
      Phi (uniformBounds P r L.succ) = (outflowFlux P r lam 0 x).ofLp L := by
    intro L
    rw [outflowFlux_apply, pow_zero, one_apply_eq_self, uniformBounds_apply, Fin.val_succ]
    dsimp only [Phi]
    rw [(eq_sub_of_add_eq (finProdFinEquiv_last_add_one P r L)).symm]
  ext K
  have hK := hclosure K
  rw [weightedParentAvg_uniform_eq_parentAvg, weightedParentAvg_uniform_eq_parentAvg] at hK
  have hwidth : parentWidth (fun _ : Fin (P * r) ↦ (1 : ℝ)) (uniformBounds P r) K = (r : ℝ) := by
    rw [parentWidth_apply, sum_parentBlock_uniform K (fun _ ↦ (1 : ℝ))]
    simp
  rw [hwidth, hflux K, hflux (K - 1)] at hK
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, periodicDiff_apply, hK]
  ring

/-- Arbitrary-step recovery of `parentAvg_upwindOp_succ` via `uniform_upwind_flux_closure_eq`
applied to $z = A_\lambda^t x$, together with the Section 7.6 zero-discrepancy check. -/
theorem uniform_upwind_flux_closure_succ (P r : ℕ) [NeZero P] [NeZero r] (lam : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin (P * r))) :
    parentAvg P r ((upwindOp (P * r) lam ^ (t + 1)) x) =
      parentAvg P r ((upwindOp (P * r) lam ^ t) x) -
        (r : ℝ)⁻¹ • periodicDiff P (outflowFlux P r lam t x) := by
  have hstep : (upwindOp (P * r) lam ^ (t + 1)) x =
      upwindOp (P * r) lam ((upwindOp (P * r) lam ^ t) x) := by
    rw [pow_succ', mul_apply_eq_comp]
  have hout : outflowFlux P r lam 0 ((upwindOp (P * r) lam ^ t) x) =
      outflowFlux P r lam t x := by
    ext K
    rw [outflowFlux_apply, pow_zero, one_apply_eq_self, outflowFlux_apply]
  rw [hstep, uniform_upwind_flux_closure_eq P r lam ((upwindOp (P * r) lam ^ t) x), hout]

end UniformSpecialization

end Papers.arxiv_2608_08633
