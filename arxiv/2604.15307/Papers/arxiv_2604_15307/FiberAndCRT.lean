module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenta Kasai, "Heuristic Search for
   Minimum-Distance Upper-Bound Witnesses in Quantum APM-LDPC Codes", arXiv:2604.15307
   (v1, 2026-04-16), https://arxiv.org/abs/2604.15307v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2604_15307.LatentAndLifts

/-!
# Selected-Fiber Quotient and CRT-Stripe Restricted-Lift Upper Bounds

Formalization of Subsections 5.3 and 5.4 of Kenta Kasai, *Heuristic Search for Minimum-Distance
Upper-Bound Witnesses in Quantum APM-LDPC Codes* (`arXiv:2604.15307v1`), establishing CSS minimum
distance upper bounds from selected-fiber quotient lifts and Chinese-remainder-theorem (CRT) stripe
subspaces.

## Main declarations

* **Selected-fiber quotient lifts (Subsection 5.3)**:
  `Papers.arxiv_2604_15307.fiberLift`,
  `Papers.arxiv_2604_15307.multiFiberLift`,
  `Papers.arxiv_2604_15307.fiberQuotientSubspace`,
  `Papers.arxiv_2604_15307.fiberQuotientSubspace_univ_eq_multiBlockSubmodule`,
  `Papers.arxiv_2604_15307.restrictedCheckMatrix`,
  `Papers.arxiv_2604_15307.fiber_syndrome_iff`,
  `Papers.arxiv_2604_15307.hammingWeight_multiFiberLift`,
  `Papers.arxiv_2604_15307.fiber_quotient_upper_X`,
  `Papers.arxiv_2604_15307.fiber_quotient_upper_X_nlat`,
  `Papers.arxiv_2604_15307.fiber_quotient_upper_Z`,
  `Papers.arxiv_2604_15307.fiber_quotient_upper_Z_nlat`.
* **CRT-stripe compression (Subsection 5.4)**:
  `Papers.arxiv_2604_15307.crtStripeVec₁`,
  `Papers.arxiv_2604_15307.crtStripeVec₂`,
  `Papers.arxiv_2604_15307.crtStripeVec₁_chineseRemainder`,
  `Papers.arxiv_2604_15307.crtStripeVec₂_chineseRemainder`,
  `Papers.arxiv_2604_15307.crtSingleBlockSubspace`,
  `Papers.arxiv_2604_15307.crtStripeSubspace`,
  `Papers.arxiv_2604_15307.multiBlockSubmodule_le_crtStripeSubspace`,
  `Papers.arxiv_2604_15307.multiBlockSubmodule_le_crtStripeSubspace_comm`,
  `Papers.arxiv_2604_15307.crtUpperBoundX`,
  `Papers.arxiv_2604_15307.crtUpperBoundZ`,
  `Papers.arxiv_2604_15307.distX_le_crtUpperBoundX`,
  `Papers.arxiv_2604_15307.distZ_le_crtUpperBoundZ`,
  `Papers.arxiv_2604_15307.crt_compression_upper_X`,
  `Papers.arxiv_2604_15307.crt_compression_upper_X_nlat`,
  `Papers.arxiv_2604_15307.crt_compression_upper_Z`,
  `Papers.arxiv_2604_15307.crt_compression_upper_Z_nlat`.

## Source correspondence

* Subsection 5.3:
  * Definition 5.5: `fiberLift`, `multiFiberLift`,
    `fiberQuotientSubspace`, `fiberQuotientSubspace_univ_eq_multiBlockSubmodule`,
    `restrictedCheckMatrix`.
  * Lemma 5.6: `fiber_syndrome_iff`,
    `hammingWeight_multiFiberLift`.
  * Proposition 5.7: `fiber_quotient_upper_X`,
    `fiber_quotient_upper_X_nlat`, `fiber_quotient_upper_Z`, `fiber_quotient_upper_Z_nlat`.
* Subsection 5.4:
  * Definition 5.8: `crtStripeVec₁`, `crtStripeVec₂`,
    `crtStripeVec₁_chineseRemainder`, `crtStripeVec₂_chineseRemainder`,
    `crtSingleBlockSubspace`, `crtStripeSubspace`, `multiBlockSubmodule_le_crtStripeSubspace`,
    `multiBlockSubmodule_le_crtStripeSubspace_comm`.
  * Proposition 5.9: `crtUpperBoundX`, `crtUpperBoundZ`,
    `distX_le_crtUpperBoundX`, `distZ_le_crtUpperBoundZ`, `crt_compression_upper_X`,
    `crt_compression_upper_X_nlat`, `crt_compression_upper_Z`, `crt_compression_upper_Z_nlat`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_15307

open Matrix Finset

private lemma hammingWeight_prod_fiber {α β : Type*} [Fintype α] [Fintype β]
    (x : α × β → ZMod 2) :
    hammingWeight x = ∑ a : α, hammingWeight (fun b ↦ x (a, b)) := by
  simp only [hammingWeight_def, Finset.card_filter, Fintype.sum_prod_type]

private lemma fin_natCast_zmod_fiber {m : ℕ} [NeZero m] (i : Fin m) :
    (i.val : ZMod m) = ZMod.finEquiv m i := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ k =>
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
    rfl

private def fiberBlockwiseMap (N A B : ℕ) (f : (Fin A → ZMod 2) →ₗ[ZMod 2] (Fin B → ZMod 2)) :
    (Fin (N * A) → ZMod 2) →ₗ[ZMod 2] (Fin (N * B) → ZMod 2) where
  toFun x idx :=
    let kb := finProdFinEquiv.symm idx
    f (fun a ↦ x (finProdFinEquiv (kb.1, a))) kb.2
  map_add' x y := by
    ext idx
    exact congrFun (map_add f (fun a ↦ x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))
      (fun a ↦ y (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))) _
  map_smul' c x := by
    ext idx
    exact congrFun (map_smul f c (fun a ↦ x (finProdFinEquiv ((finProdFinEquiv.symm idx).1, a)))) _

/-! ### Fiber-quotient special case (Subsection 5.3) -/

/-- Single-block selected-fiber lift `\phi_{m, S} : \mathbb{F}_2^Q \to \mathbb{F}_2^P`, placing
`y_t` at coordinates `t + k Q` with `k \in S` and `0` otherwise. -/
def fiberLift {P m Q : ℕ} (hP : P = m * Q) (S : Finset (ZMod m)) :
    (Fin Q → ZMod 2) →ₗ[ZMod 2] (Fin P → ZMod 2) where
  toFun y p :=
    let tj := (blockIndexEquiv hP).symm p
    if (tj.2.val : ZMod m) ∈ S then y tj.1 else 0
  map_add' y₁ y₂ := by ext p; dsimp; split_ifs <;> simp
  map_smul' c y := by ext p; dsimp; split_ifs <;> simp

/-- Linear-index evaluation of `fiberLift`. -/
@[simp]
theorem fiberLift_apply {P m Q : ℕ} (hP : P = m * Q) (S : Finset (ZMod m))
    (y : Fin Q → ZMod 2) (p : Fin P) :
    fiberLift hP S y p =
      if (((blockIndexEquiv hP).symm p).2.val : ZMod m) ∈ S then
        y ((blockIndexEquiv hP).symm p).1
      else 0 := by
  unfold fiberLift; rfl

/-- Coset-coordinate evaluation of `fiberLift`. -/
theorem fiberLift_blockIndexEquiv {P m Q : ℕ} (hP : P = m * Q) (S : Finset (ZMod m))
    (y : Fin Q → ZMod 2) (t : Fin Q) (j : Fin m) :
    fiberLift hP S y (blockIndexEquiv hP (t, j)) =
      if (j.val : ZMod m) ∈ S then y t else 0 := by
  simp

/-- Multi-block selected-fiber lift `\Phi_{m, S, N} : \mathbb{F}_2^{N Q} \to \mathbb{F}_2^{N P}`
applied blockwise over `N` blocks. -/
def multiFiberLift (N : ℕ) {P m Q : ℕ} (hP : P = m * Q) (S : Finset (ZMod m)) :
    (Fin (N * Q) → ZMod 2) →ₗ[ZMod 2] (Fin (N * P) → ZMod 2) :=
  fiberBlockwiseMap N Q P (fiberLift hP S)

/-- Block-coordinate evaluation of `multiFiberLift`. -/
theorem multiFiberLift_finProdFinEquiv (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (S : Finset (ZMod m)) (y : Fin (N * Q) → ZMod 2) (k : Fin N) (p : Fin P) :
    multiFiberLift N hP S y (finProdFinEquiv (k, p)) =
      fiberLift hP S (fun t ↦ y (finProdFinEquiv (k, t))) p := by
  unfold multiFiberLift fiberBlockwiseMap; dsimp; rw [Equiv.symm_apply_apply]

/-- Fiber-quotient subspace `\mathcal{F}_{m, S} = \mathrm{im}(\Phi_{m, S, N}) \subseteq
\mathbb{F}_2^{N P}` of pattern `S \subseteq \mathbb{Z}/m\mathbb{Z}`. -/
def fiberQuotientSubspace (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (S : Finset (ZMod m)) : Submodule (ZMod 2) (Fin (N * P) → ZMod 2) :=
  LinearMap.range (multiFiberLift N hP S)

/-- Defining equation for `fiberQuotientSubspace`. -/
theorem fiberQuotientSubspace_def (N : ℕ) {P m Q : ℕ} (hP : P = m * Q)
    (S : Finset (ZMod m)) :
    fiberQuotientSubspace N hP S = LinearMap.range (multiFiberLift N hP S) := by
  unfold fiberQuotientSubspace; rfl

/-- For the full fiber pattern `S = \mathbb{Z}/m\mathbb{Z}`, the fiber-quotient subspace
`\mathcal{F}_{m, \mathbb{Z}/m\mathbb{Z}}` coincides with the `m`-block-constant subspace
`U_m(N P)`. -/
theorem fiberQuotientSubspace_univ_eq_multiBlockSubmodule (N : ℕ) {P m Q : ℕ} [NeZero m]
    (hP : P = m * Q) :
    fiberQuotientSubspace N hP Finset.univ = multiBlockSubmodule N hP := by
  have hlift_eq : multiFiberLift N hP Finset.univ = multiBlockLift N hP := by
    apply LinearMap.ext; intro y; ext idx
    obtain ⟨⟨k, p⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [multiFiberLift_finProdFinEquiv, multiBlockLift_finProdFinEquiv]; simp
  rw [fiberQuotientSubspace_def, hlift_eq]
  ext x
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨xBar, rfl⟩
    exact multiBlockLift_mem_multiBlockSubmodule N hP xBar
  · intro hx
    by_cases hPz : P = 0
    · refine ⟨0, funext fun i ↦ False.elim ?_⟩
      have hi : i.val < N * 0 := hPz ▸ i.isLt
      simp at hi
    · have hneP : NeZero P := ⟨hPz⟩
      exact ⟨multiBlockCompress N hP x, multiBlockLift_multiBlockCompress_of_mem N hP hx⟩

/-- Restricted parity-check matrix `H^{(m, S)} = H \Phi` obtained by composing a parity-check
matrix `H` with a linear lift `\Phi`. -/
noncomputable def restrictedCheckMatrix {r n n' : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (Phi : (Fin n' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    Matrix (Fin r) (Fin n') (ZMod 2) :=
  H * LinearMap.toMatrix' Phi

/-- Defining equation for `restrictedCheckMatrix`. -/
theorem restrictedCheckMatrix_def {r n n' : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (Phi : (Fin n' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) :
    restrictedCheckMatrix H Phi = H * LinearMap.toMatrix' Phi := by
  unfold restrictedCheckMatrix; rfl

/-- Matrix-vector product with `restrictedCheckMatrix H Phi` equals `H *ᵥ Phi xBar`. -/
@[simp]
theorem restrictedCheckMatrix_mulVec {r n n' : ℕ} (H : Matrix (Fin r) (Fin n) (ZMod 2))
    (Phi : (Fin n' → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (xBar : Fin n' → ZMod 2) :
    restrictedCheckMatrix H Phi *ᵥ xBar = H *ᵥ Phi xBar := by
  rw [restrictedCheckMatrix_def, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

/-- Check restriction for fiber quotients: `H \Phi_{m, S, N}(\bar{x})^{\mathsf T} = 0`
if and only if `H^{(m, S)} \bar{x}^{\mathsf T} = 0`. -/
theorem fiber_syndrome_iff {r N P m Q : ℕ} (hP : P = m * Q)
    (S : Finset (ZMod m)) (H : Matrix (Fin r) (Fin (N * P)) (ZMod 2))
    (xBar : Fin (N * Q) → ZMod 2) :
    H *ᵥ multiFiberLift N hP S xBar = 0 ↔
      restrictedCheckMatrix H (multiFiberLift N hP S) *ᵥ xBar = 0 := by
  rw [restrictedCheckMatrix_mulVec]

private lemma hammingWeight_fiberLift_single {P m Q : ℕ} [NeZero m] (hP : P = m * Q)
    (S : Finset (ZMod m)) (uBar : Fin Q → ZMod 2) :
    hammingWeight (fiberLift hP S uBar) = S.card * hammingWeight uBar := by
  have hcard : (Finset.univ.filter fun j : Fin m ↦ (j.val : ZMod m) ∈ S).card = S.card := by
    refine Finset.card_bij (fun j _ ↦ (j.val : ZMod m))
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      (fun j₁ _ j₂ _ h ↦ (ZMod.finEquiv m).injective (by simpa [fin_natCast_zmod_fiber] using h))
      (fun r hr ↦ ⟨(ZMod.finEquiv m).symm r, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa [fin_natCast_zmod_fiber] using hr⟩,
        by simp [fin_natCast_zmod_fiber]⟩)
  rw [← hcard, ← hammingWeight_comp_equiv (blockIndexEquiv hP), hammingWeight_prod_fiber]
  have hterm : ∀ t : Fin Q,
      hammingWeight (fun j : Fin m ↦ (fiberLift hP S uBar ∘ blockIndexEquiv hP) (t, j)) =
        if uBar t ≠ 0 then
          (Finset.univ.filter fun j : Fin m ↦ (j.val : ZMod m) ∈ S).card
        else 0 := by
    intro t
    by_cases ht : uBar t = 0
    · simp [ht, Pi.zero_def]
    · rw [hammingWeight_def]
      simp only [Function.comp_apply, fiberLift_blockIndexEquiv, ht, ne_eq, not_false_eq_true,
        ↓reduceIte]
      congr 1
      ext j
      by_cases hj : (j.val : ZMod m) ∈ S <;> simp [hj, ht]
  simp_rw [hterm, hammingWeight_def, Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs <;> ring

/-- Fiber-pattern lift scales Hamming weight by `|S|`:
`\mathrm{wt}(\Phi_{m, S, N}(y)) = |S| \, \mathrm{wt}(y)`. -/
theorem hammingWeight_multiFiberLift (N : ℕ) {P m Q : ℕ} [NeZero m] (hP : P = m * Q)
    (S : Finset (ZMod m)) (y : Fin (N * Q) → ZMod 2) :
    hammingWeight (multiFiberLift N hP S y) = S.card * hammingWeight y := by
  rw [← hammingWeight_comp_equiv finProdFinEquiv, hammingWeight_prod_fiber]
  have hblock : ∀ k : Fin N,
      hammingWeight (fun p : Fin P ↦ (multiFiberLift N hP S y ∘ finProdFinEquiv) (k, p)) =
        S.card * hammingWeight (fun t : Fin Q ↦ y (finProdFinEquiv (k, t))) := by
    intro k
    have hslice : (fun p : Fin P ↦ (multiFiberLift N hP S y ∘ finProdFinEquiv) (k, p)) =
        fiberLift hP S (fun t ↦ y (finProdFinEquiv (k, t))) := by
      ext p; exact multiFiberLift_finProdFinEquiv N hP S y k p
    rw [hslice, hammingWeight_fiberLift_single hP S]
  have hy : (∑ k : Fin N, hammingWeight (fun t : Fin Q ↦ y (finProdFinEquiv (k, t)))) =
      hammingWeight y := by
    rw [← hammingWeight_comp_equiv finProdFinEquiv, hammingWeight_prod_fiber]
    rfl
  simp_rw [hblock]
  rw [← Finset.mul_sum, hy]

/-- Fiber-quotient overall `X` distance upper bound: if `H_Z^{(m, S)} \bar{x}^{\mathsf T} = 0`
and `\Phi_{m, S, L}(\bar{x}) \notin \mathrm{Row}(H_X)`, then
`d_X \le |S| \, \mathrm{wt}(\bar{x})`. -/
theorem fiber_quotient_upper_X {rX rXLat rZ rZLat M P m Q : ℕ} [NeZero m]
    (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (hP : P = m * Q)
    (S : Finset (ZMod m)) {xBar : Fin (2 * M * Q) → ZMod 2}
    (hker : restrictedCheckMatrix C.HZ (multiFiberLift (2 * M) hP S) *ᵥ xBar = 0)
    (hrow : multiFiberLift (2 * M) hP S xBar ∉ C.HX.generatedBy) :
    C.distX ≤ S.card * hammingWeight xBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiFiberLift (2 * M) hP S xBar]
  exact restricted_lift_upper_X C _ ((fiber_syndrome_iff hP S C.HZ xBar).mpr hker) hrow

/-- Fiber-quotient non-latent `X` distance upper bound: if in addition
`\Phi_{m, S, L}(\bar{x}) \notin \mathrm{Row}(\tilde{H}_X)`, then
`d_X^{(\mathrm{nlat})} \le |S| \, \mathrm{wt}(\bar{x})`. -/
theorem fiber_quotient_upper_X_nlat {rX rXLat rZ rZLat M P m Q : ℕ} [NeZero m]
    (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (hP : P = m * Q)
    (S : Finset (ZMod m)) {xBar : Fin (2 * M * Q) → ZMod 2}
    (hker : restrictedCheckMatrix C.HZ (multiFiberLift (2 * M) hP S) *ᵥ xBar = 0)
    (hrow : multiFiberLift (2 * M) hP S xBar ∉ C.HX.generatedBy)
    (hnlat : multiFiberLift (2 * M) hP S xBar ∉ C.HXLat.generatedBy) :
    C.distXNLat ≤ S.card * hammingWeight xBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiFiberLift (2 * M) hP S xBar]
  exact restricted_lift_upper_X_nlat C _ ((fiber_syndrome_iff hP S C.HZ xBar).mpr hker) hrow hnlat

/-- Fiber-quotient overall `Z` distance upper bound: if `H_X^{(m, S)} \bar{z}^{\mathsf T} = 0`
and `\Phi_{m, S, L}(\bar{z}) \notin \mathrm{Row}(H_Z)`, then
`d_Z \le |S| \, \mathrm{wt}(\bar{z})`. -/
theorem fiber_quotient_upper_Z {rX rXLat rZ rZLat M P m Q : ℕ} [NeZero m]
    (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (hP : P = m * Q)
    (S : Finset (ZMod m)) {zBar : Fin (2 * M * Q) → ZMod 2}
    (hker : restrictedCheckMatrix C.HX (multiFiberLift (2 * M) hP S) *ᵥ zBar = 0)
    (hrow : multiFiberLift (2 * M) hP S zBar ∉ C.HZ.generatedBy) :
    C.distZ ≤ S.card * hammingWeight zBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiFiberLift (2 * M) hP S zBar]
  exact restricted_lift_upper_Z C _ ((fiber_syndrome_iff hP S C.HX zBar).mpr hker) hrow

/-- Fiber-quotient non-latent `Z` distance upper bound: if in addition
`\Phi_{m, S, L}(\bar{z}) \notin \mathrm{Row}(\tilde{H}_Z)`, then
`d_Z^{(\mathrm{nlat})} \le |S| \, \mathrm{wt}(\bar{z})`. -/
theorem fiber_quotient_upper_Z_nlat {rX rXLat rZ rZLat M P m Q : ℕ} [NeZero m]
    (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (hP : P = m * Q)
    (S : Finset (ZMod m)) {zBar : Fin (2 * M * Q) → ZMod 2}
    (hker : restrictedCheckMatrix C.HX (multiFiberLift (2 * M) hP S) *ᵥ zBar = 0)
    (hrow : multiFiberLift (2 * M) hP S zBar ∉ C.HZ.generatedBy)
    (hnlat : multiFiberLift (2 * M) hP S zBar ∉ C.HZLat.generatedBy) :
    C.distZNLat ≤ S.card * hammingWeight zBar := by
  rw [← Nat.cast_mul, ← hammingWeight_multiFiberLift (2 * M) hP S zBar]
  exact restricted_lift_upper_Z_nlat C _ ((fiber_syndrome_iff hP S C.HX zBar).mpr hker) hrow hnlat

/-! ### CRT-compression special case (Subsection 5.4) -/

/-- Indicator vector `\mathbf{1}_{\{x \in \mathbb{Z}_P : x \equiv r \pmod{q_1}\}}` of the first
CRT residue class `r \in \mathrm{Fin}\, q_1`. -/
def crtStripeVec₁ (P q₁ : ℕ) (r : Fin q₁) : Fin P → ZMod 2 :=
  indicatorVec (Finset.univ.filter fun p : Fin P ↦ p.val % q₁ = r.val)

/-- Indicator vector `\mathbf{1}_{\{x \in \mathbb{Z}_P : x \equiv s \pmod{q_2}\}}` of the second
CRT residue class `s \in \mathrm{Fin}\, q_2`. -/
def crtStripeVec₂ (P q₂ : ℕ) (s : Fin q₂) : Fin P → ZMod 2 :=
  indicatorVec (Finset.univ.filter fun p : Fin P ↦ p.val % q₂ = s.val)

/-- Coordinate evaluation of `crtStripeVec₁`. -/
@[simp]
theorem crtStripeVec₁_apply (P q₁ : ℕ) (r : Fin q₁) (p : Fin P) :
    crtStripeVec₁ P q₁ r p = if p.val % q₁ = r.val then 1 else 0 := by
  unfold crtStripeVec₁; simp

/-- Coordinate evaluation of `crtStripeVec₂`. -/
@[simp]
theorem crtStripeVec₂_apply (P q₂ : ℕ) (s : Fin q₂) (p : Fin P) :
    crtStripeVec₂ P q₂ s p = if p.val % q₂ = s.val then 1 else 0 := by
  unfold crtStripeVec₂; simp

/-- When `P = q_1 * q_2` with `\gcd(q_1, q_2) = 1`, `crtStripeVec₁` selects coordinates whose
first `ZMod.chineseRemainder` component equals `r`. -/
theorem crtStripeVec₁_chineseRemainder {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (r : Fin q₁) (p : Fin (q₁ * q₂)) :
    crtStripeVec₁ (q₁ * q₂) q₁ r p =
      if (ZMod.chineseRemainder hcop (p.val : ZMod (q₁ * q₂))).1 = (r.val : ZMod q₁) then 1
      else 0 := by
  have hq₁ : NeZero q₁ := ⟨r.pos.ne'⟩
  rw [crtStripeVec₁_apply]
  congr 1
  rw [propext_iff]
  have hfst : (ZMod.chineseRemainder hcop (p.val : ZMod (q₁ * q₂))).1 = (p.val : ZMod q₁) := by
    simp [ZMod.chineseRemainder]
  rw [hfst]
  constructor
  · intro h
    have hcast : ((p.val % q₁ : ℕ) : ZMod q₁) = (r.val : ZMod q₁) := by rw [h]
    rwa [ZMod.natCast_mod] at hcast
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt r.isLt] at hv

/-- When `P = q_1 * q_2` with `\gcd(q_1, q_2) = 1`, `crtStripeVec₂` selects coordinates whose
second `ZMod.chineseRemainder` component equals `s`. -/
theorem crtStripeVec₂_chineseRemainder {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (s : Fin q₂) (p : Fin (q₁ * q₂)) :
    crtStripeVec₂ (q₁ * q₂) q₂ s p =
      if (ZMod.chineseRemainder hcop (p.val : ZMod (q₁ * q₂))).2 = (s.val : ZMod q₂) then 1
      else 0 := by
  have hq₂ : NeZero q₂ := ⟨s.pos.ne'⟩
  rw [crtStripeVec₂_apply]
  congr 1
  rw [propext_iff]
  have hsnd : (ZMod.chineseRemainder hcop (p.val : ZMod (q₁ * q₂))).2 = (p.val : ZMod q₂) := by
    simp [ZMod.chineseRemainder]
  rw [hsnd]
  constructor
  · intro h
    have hcast : ((p.val % q₂ : ℕ) : ZMod q₂) = (s.val : ZMod q₂) := by rw [h]
    rwa [ZMod.natCast_mod] at hcast
  · intro h
    have hv := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt s.isLt] at hv

/-- Single-block CRT stripe subspace `\mathcal{S}^{(1)}_{q_1, q_2} \subseteq \mathbb{F}_2^P`
spanned by the modulo-`q_1` and modulo-`q_2` stripe indicator vectors. -/
def crtSingleBlockSubspace (P q₁ q₂ : ℕ) : Submodule (ZMod 2) (Fin P → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (crtStripeVec₁ P q₁) ∪ Set.range (crtStripeVec₂ P q₂))

/-- Defining equation for `crtSingleBlockSubspace`. -/
theorem crtSingleBlockSubspace_def (P q₁ q₂ : ℕ) :
    crtSingleBlockSubspace P q₁ q₂ = Submodule.span (ZMod 2)
      (Set.range (crtStripeVec₁ P q₁) ∪ Set.range (crtStripeVec₂ P q₂)) := by
  unfold crtSingleBlockSubspace; rfl

/-- Full-length CRT stripe subspace `\mathcal{S}^{\mathrm{crt}}_{q_1, q_2} \subseteq
\mathbb{F}_2^{N P}` formed as the blockwise direct sum of `\mathcal{S}^{(1)}_{q_1, q_2}` over
`N` blocks. -/
def crtStripeSubspace (N P q₁ q₂ : ℕ) : Submodule (ZMod 2) (Fin (N * P) → ZMod 2) where
  carrier := {x | ∀ k : Fin N, (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) ∈
    crtSingleBlockSubspace P q₁ q₂}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' hx hy k := Submodule.add_mem _ (hx k) (hy k)
  smul_mem' c _ hx k := Submodule.smul_mem _ c (hx k)

/-- Membership characterization for `crtStripeSubspace`. -/
@[simp]
theorem mem_crtStripeSubspace_iff (N P q₁ q₂ : ℕ) (x : Fin (N * P) → ZMod 2) :
    x ∈ crtStripeSubspace N P q₁ q₂ ↔
      ∀ k : Fin N, (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) ∈
        crtSingleBlockSubspace P q₁ q₂ :=
  Iff.rfl

private lemma blockLift_single_eq_stripe {P m Q : ℕ} (hP : P = m * Q) (s : Fin Q) :
    blockLift hP (Pi.single s 1) =
      indicatorVec (Finset.univ.filter fun p : Fin P ↦ p.val % Q = s.val) := by
  ext p
  obtain ⟨⟨t, j⟩, rfl⟩ := (blockIndexEquiv hP).surjective p
  rw [blockLift_blockIndexEquiv]
  simp only [indicatorVec_apply, Finset.mem_filter, Finset.mem_univ, true_and,
    blockIndexEquiv_apply]
  have hmod : (t.val + Q * j.val) % Q = t.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt t.isLt]
  rw [hmod]
  simp only [Pi.single_apply, Fin.ext_iff]

private lemma multiBlockSubmodule_le_crtStripeSubspace_aux (N P m Q q₁ q₂ : ℕ)
    (hP : P = m * Q)
    (hgen : ∀ s : Fin Q,
      indicatorVec (Finset.univ.filter fun p : Fin P ↦ p.val % Q = s.val) ∈
        crtSingleBlockSubspace P q₁ q₂) :
    multiBlockSubmodule N hP ≤ crtStripeSubspace N P q₁ q₂ := by
  intro x hx k
  by_cases hPz : P = 0
  · have hzero : (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) = 0 :=
      funext fun p ↦ False.elim (by have := p.isLt; omega)
    rw [hzero]
    exact Submodule.zero_mem _
  · have hneP : NeZero P := ⟨hPz⟩
    set uBar := blockCompress hP (fun p : Fin P ↦ x (finProdFinEquiv (k, p)))
    have hdecomp : uBar = ∑ s : Fin Q, uBar s • Pi.single s (1 : ZMod 2) := by
      ext s
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single s (fun y _ hy ↦ by simp [Pi.single_eq_of_ne hy.symm])
        (fun h ↦ False.elim (h (Finset.mem_univ s)))]
      simp
    have hu : (fun p : Fin P ↦ x (finProdFinEquiv (k, p))) =
        ∑ s : Fin Q, uBar s •
          indicatorVec (Finset.univ.filter fun p : Fin P ↦ p.val % Q = s.val) := by
      have hlift := congrArg (blockLift hP) hdecomp
      rw [blockLift_blockCompress_of_mem hP ((mem_multiBlockSubmodule_iff N hP x).mp hx k),
        map_sum] at hlift
      simp_rw [map_smul, blockLift_single_eq_stripe hP] at hlift
      exact hlift
    rw [hu]
    exact Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (hgen s)

/-- Every `q_1`-block-constant vector (for `P = q_1 * q_2`) belongs to the CRT stripe subspace
`\mathcal{S}^{\mathrm{crt}}_{q_1, q_2}`. -/
theorem multiBlockSubmodule_le_crtStripeSubspace (N : ℕ) {P q₁ q₂ : ℕ} (hP : P = q₁ * q₂) :
    multiBlockSubmodule N hP ≤ crtStripeSubspace N P q₁ q₂ := by
  refine multiBlockSubmodule_le_crtStripeSubspace_aux N P q₁ q₂ q₁ q₂ hP fun s ↦ ?_
  rw [crtSingleBlockSubspace_def]; exact Submodule.subset_span (Or.inr ⟨s, rfl⟩)

/-- Every `q_2`-block-constant vector (for `P = q_2 * q_1`) also belongs to the CRT stripe
subspace `\mathcal{S}^{\mathrm{crt}}_{q_1, q_2}`. -/
theorem multiBlockSubmodule_le_crtStripeSubspace_comm (N : ℕ) {P q₁ q₂ : ℕ} (hP : P = q₂ * q₁) :
    multiBlockSubmodule N hP ≤ crtStripeSubspace N P q₁ q₂ := by
  refine multiBlockSubmodule_le_crtStripeSubspace_aux N P q₂ q₁ q₁ q₂ hP fun r ↦ ?_
  rw [crtSingleBlockSubspace_def]; exact Submodule.subset_span (Or.inl ⟨r, rfl⟩)

section CRTUpper

variable {rX rXLat rZ rZLat M P : ℕ}

/-- CRT-compression `X` upper bound `u_X^{\mathrm{crt}}(q_1, q_2)` over
`\mathcal{S}^{\mathrm{crt}}_{q_1, q_2} \cap \mathrm{Ker}(H_Z) \setminus \mathrm{Row}(H_X)`. -/
noncomputable def crtUpperBoundX (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    ℕ∞ :=
  minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
    C.logicalRepsX)

/-- CRT-compression `Z` upper bound `u_Z^{\mathrm{crt}}(q_1, q_2)` over
`\mathcal{S}^{\mathrm{crt}}_{q_1, q_2} \cap \mathrm{Ker}(H_X) \setminus \mathrm{Row}(H_Z)`. -/
noncomputable def crtUpperBoundZ (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    ℕ∞ :=
  minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
    C.logicalRepsZ)

/-- Defining equation for `crtUpperBoundX`. -/
theorem crtUpperBoundX_def (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    crtUpperBoundX C q₁ q₂ =
      minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
        C.logicalRepsX) := by
  unfold crtUpperBoundX; rfl

/-- Defining equation for `crtUpperBoundZ`. -/
theorem crtUpperBoundZ_def (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    crtUpperBoundZ C q₁ q₂ =
      minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
        C.logicalRepsZ) := by
  unfold crtUpperBoundZ; rfl

private noncomputable def crtUpperBoundXNLat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) : ℕ∞ :=
  minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
    (C.logicalRepsX \ (C.HXLat.generatedBy : Set (Fin (2 * M * P) → ZMod 2))))

private noncomputable def crtUpperBoundZNLat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) : ℕ∞ :=
  minWeight ((crtStripeSubspace (2 * M) P q₁ q₂ : Set (Fin (2 * M * P) → ZMod 2)) ∩
    (C.logicalRepsZ \ (C.HZLat.generatedBy : Set (Fin (2 * M * P) → ZMod 2))))

/-- The overall `X` distance is at most `crtUpperBoundX C q₁ q₂`. -/
theorem distX_le_crtUpperBoundX (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    C.distX ≤ crtUpperBoundX C q₁ q₂ := by
  rw [C.distX_def, crtUpperBoundX_def]
  exact le_minWeight fun _ hx ↦ minWeight_le hx.2

/-- The overall `Z` distance is at most `crtUpperBoundZ C q₁ q₂`. -/
theorem distZ_le_crtUpperBoundZ (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ) :
    C.distZ ≤ crtUpperBoundZ C q₁ q₂ := by
  rw [C.distZ_def, crtUpperBoundZ_def]
  exact le_minWeight fun _ hz ↦ minWeight_le hz.2

private lemma distXNLat_le_crtUpperBoundXNLat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) : C.distXNLat ≤ crtUpperBoundXNLat C q₁ q₂ := by
  rw [C.distXNLat_def]; exact le_minWeight fun _ hx ↦ minWeight_le hx.2

private lemma distZNLat_le_crtUpperBoundZNLat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) : C.distZNLat ≤ crtUpperBoundZNLat C q₁ q₂ := by
  rw [C.distZNLat_def]; exact le_minWeight fun _ hz ↦ minWeight_le hz.2

/-- CRT-compression witness bound for overall `X` distance. -/
theorem crt_compression_upper_X (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ)
    {x : Fin (2 * M * P) → ZMod 2} (hxS : x ∈ crtStripeSubspace (2 * M) P q₁ q₂)
    (hker : C.HZ *ᵥ x = 0) (hrow : x ∉ C.HX.generatedBy) : C.distX ≤ hammingWeight x :=
  le_trans (distX_le_crtUpperBoundX C q₁ q₂)
    (minWeight_le ⟨hxS, (C.mem_logicalRepsX_iff x).mpr ⟨hker, hrow⟩⟩)

/-- CRT-compression witness bound for non-latent `X` distance. -/
theorem crt_compression_upper_X_nlat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) {x : Fin (2 * M * P) → ZMod 2} (hxS : x ∈ crtStripeSubspace (2 * M) P q₁ q₂)
    (hker : C.HZ *ᵥ x = 0) (hrow : x ∉ C.HX.generatedBy) (hnlat : x ∉ C.HXLat.generatedBy) :
    C.distXNLat ≤ hammingWeight x :=
  le_trans (distXNLat_le_crtUpperBoundXNLat C q₁ q₂)
    (minWeight_le ⟨hxS, (C.mem_logicalRepsX_iff x).mpr ⟨hker, hrow⟩, hnlat⟩)

/-- CRT-compression witness bound for overall `Z` distance. -/
theorem crt_compression_upper_Z (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P)) (q₁ q₂ : ℕ)
    {z : Fin (2 * M * P) → ZMod 2} (hzS : z ∈ crtStripeSubspace (2 * M) P q₁ q₂)
    (hker : C.HX *ᵥ z = 0) (hrow : z ∉ C.HZ.generatedBy) : C.distZ ≤ hammingWeight z :=
  le_trans (distZ_le_crtUpperBoundZ C q₁ q₂)
    (minWeight_le ⟨hzS, (C.mem_logicalRepsZ_iff z).mpr ⟨hker, hrow⟩⟩)

/-- CRT-compression witness bound for non-latent `Z` distance. -/
theorem crt_compression_upper_Z_nlat (C : CSSDecomposition rX rXLat rZ rZLat (2 * M * P))
    (q₁ q₂ : ℕ) {z : Fin (2 * M * P) → ZMod 2} (hzS : z ∈ crtStripeSubspace (2 * M) P q₁ q₂)
    (hker : C.HX *ᵥ z = 0) (hrow : z ∉ C.HZ.generatedBy) (hnlat : z ∉ C.HZLat.generatedBy) :
    C.distZNLat ≤ hammingWeight z :=
  le_trans (distZNLat_le_crtUpperBoundZNLat C q₁ q₂)
    (minWeight_le ⟨hzS, (C.mem_logicalRepsZ_iff z).mpr ⟨hker, hrow⟩, hnlat⟩)

end CRTUpper

end Papers.arxiv_2604_15307

end
