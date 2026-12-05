module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02097.NonCliffordDressing
public import Papers.arxiv_2610_02097.NoGoTheorem

/-!
# Order-Four Clifford Exchange for Even `N` (Appendix C) and Non-Vacuity Witnesses

Constructs the locality-preserving Clifford unitary
`orderFourW := dressingR * explicitUem * dressingD`
on any finite torus with `Even Lx`, `Lx ≥ 2`, `Ly ≥ 2` (Appendix C, L2229–2473):
- `orderFourW_isZNEMSymmetry`: `orderFourW` is a general $\mathbb{Z}_N$ $e$-$m$ exchanging symmetry
  (Definition 2) with locality range `12`.
- `bareV_pow_four_conj_quditX` / `bareV_pow_four_conj_quditZ`: `(R U_{em})^4` acts by
  `X(x) ↦ X((I + M) x)` and `Z(z) ↦ Z((I - Mᵀ) z)` with `M^2 = 0` (L2356, L2360–2365).
- `orderFourW_pow_four_proportional`: `W^4 ∝ I` (L2471).
- `appendix_C_order_four_clifford_realization`: exact projective order `4` (`W^4 ∝ I` and
  `W^k ≁ I` for `0 < k < 4` when `Lx ≥ 2`, `Even Lx`, `Ly ≥ 2`, `N ≥ 2`), showing the lower bound
  of Theorems 1 and 3 is tight.
- Unconditional non-vacuity witnesses for the joint hypotheses of Theorems 1, 2, and 3.
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

section OrderFourClifford

/-- Horizontal neighbor pair swap `σ(2i, j) = (2i + 1, j)`, `σ(2i + 1, j) = (2i, j)`
(L2237). -/
def pairSwap {Lx Ly : ℕ} (v : Coord Lx Ly) : Coord Lx Ly :=
  (if v.1.val % 2 = 0 then v.1 + 1 else v.1 - 1, v.2)

/-- Definitional formula for `pairSwap`. -/
theorem pairSwap_def {Lx Ly : ℕ} (v : Coord Lx Ly) :
    pairSwap v = (if v.1.val % 2 = 0 then v.1 + 1 else v.1 - 1, v.2) := by rfl

/-- Even-column vertex set `{(2i, j)}`. -/
def evenCols (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] : Finset (Coord Lx Ly) :=
  Finset.univ.filter fun v : Coord Lx Ly ↦ v.1.val % 2 = 0

/-- Membership characterization for `evenCols`. -/
@[simp] theorem mem_evenCols {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (v : Coord Lx Ly) :
    v ∈ evenCols Lx Ly ↔ v.1.val % 2 = 0 := by simp [evenCols]

private lemma val_add_one_of_even_col {Lx : ℕ} [NeZero Lx] (hLxE : Even Lx) {x : ZMod Lx}
    (hx : x.val % 2 = 0) : (x + 1).val = x.val + 1 := by
  obtain ⟨m, rfl⟩ := hLxE
  have hlt : x.val < m + m := ZMod.val_lt x
  have hlt1 : x.val + 1 < m + m := by omega
  have h1 : x + 1 = ((x.val + 1 : ℕ) : ZMod (m + m)) := by push_cast; simp
  rw [h1, ZMod.val_natCast_of_lt hlt1]

private lemma val_sub_one_of_odd_col {Lx : ℕ} [NeZero Lx] {x : ZMod Lx}
    (hx : x.val % 2 ≠ 0) : (x - 1).val = x.val - 1 := by
  have hpos : 0 < x.val := by omega
  have hlt : x.val - 1 < Lx := by have := ZMod.val_lt x; omega
  have h1 : x - 1 = ((x.val - 1 : ℕ) : ZMod Lx) := by
    rw [Nat.cast_sub (by omega : 1 ≤ x.val), ZMod.natCast_zmod_val, Nat.cast_one]
  rw [h1, ZMod.val_natCast_of_lt hlt]

/-- `pairSwap` is an involution whenever `Even Lx`. -/
@[simp] theorem pairSwap_involutive {Lx Ly : ℕ} [NeZero Lx] (hLxE : Even Lx) (v : Coord Lx Ly) :
    pairSwap (pairSwap v) = v := by
  rw [pairSwap_def, pairSwap_def]
  by_cases hv : v.1.val % 2 = 0
  · have h1 := val_add_one_of_even_col hLxE hv
    simp [hv, show ¬ (v.1 + 1).val % 2 = 0 by omega]
  · have h1 := val_sub_one_of_odd_col hv
    simp [hv, show (v.1 - 1).val % 2 = 0 by omega]

/-- `pairSwap` flips column parity whenever `Even Lx`. -/
theorem pairSwap_not_mem_evenCols {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLxE : Even Lx)
    {v : Coord Lx Ly} (hv : v ∈ evenCols Lx Ly) : pairSwap v ∉ evenCols Lx Ly := by
  rw [mem_evenCols] at hv ⊢
  simp only [pairSwap_def, hv, ↓reduceIte]
  rw [val_add_one_of_even_col hLxE hv]
  omega

/-- Distance bound between `plaq (pairSwap v)` and `plaq v` (`≤ 2`). -/
theorem siteDist_plaq_pairSwap {Lx Ly : ℕ} [NeZero Lx] (v : Coord Lx Ly) :
    siteDist (Site.plaq (pairSwap v)) (Site.plaq v) ≤ 2 := by
  rw [pairSwap_def]
  split_ifs with hv
  · have h1 := siteDist_plaq_vEdge (v.1 + 1, v.2)
    have h2 := siteDist_plaq_vEdge_right v
    rw [siteDist_comm] at h2
    exact (siteDist_triangle (Site.plaq (v.1 + 1, v.2)) (Site.edge (vEdge (v.1 + 1, v.2)))
      (Site.plaq v)).trans (by omega)
  · have h1 := siteDist_plaq_vEdge_right (v.1 - 1, v.2)
    dsimp only at h1; rw [sub_add_cancel, Prod.mk.eta] at h1
    have h2 := siteDist_plaq_vEdge v
    rw [siteDist_comm] at h2
    exact (siteDist_triangle (Site.plaq (v.1 - 1, v.2)) (Site.edge (vEdge v))
      (Site.plaq v)).trans (by omega)

section Matrices

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly]

/-- Shared vertical edge basis vector `\mathbf{e}_{i,j}` for `v = (2i, j)` (L2274). -/
def sharedVEdgeVec (v : Coord Lx Ly) : Edge Lx Ly → ZMod N :=
  Pi.single (vEdge (v.1 + 1, v.2)) 1

/-- Computational-basis matrix `T_D` for the Clifford dressing `D` (L2286). -/
def dressingDMat : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  1 - ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v)

/-- Inverse matrix `T_D^{-1}` (L2293). -/
def dressingDInvMat : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  1 + ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v)

/-- Computational-basis matrix `T_R` for the Clifford dressing `R` (L2287). -/
def dressingRMat : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  1 - ∑ v ∈ evenCols Lx Ly,
    Matrix.vecMulVec (sharedVEdgeVec Lx Ly N v)
      (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2))

/-- Residual matrix `M` of `(R U_{em})^4` (L2348). -/
def residualM : Matrix (Edge Lx Ly) (Edge Lx Ly) (ZMod N) :=
  ∑ v ∈ evenCols Lx Ly,
    Matrix.vecMulVec (starVec Lx Ly N v + starVec Lx Ly N (v.1 + 1, v.2))
      (plaqVec Lx Ly N v + plaqVec Lx Ly N (v.1 + 1, v.2))

/-- Definitional formula for `dressingDMat`. -/
theorem dressingDMat_def :
    dressingDMat Lx Ly N =
      1 - ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v) := by rfl

/-- Definitional formula for `dressingDInvMat`. -/
theorem dressingDInvMat_def :
    dressingDInvMat Lx Ly N =
      1 + ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v) := by rfl

/-- Definitional formula for `dressingRMat`. -/
theorem dressingRMat_def :
    dressingRMat Lx Ly N =
      1 - ∑ v ∈ evenCols Lx Ly,
        Matrix.vecMulVec (sharedVEdgeVec Lx Ly N v)
          (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) := by rfl

/-- Definitional formula for `residualM`. -/
theorem residualM_def :
    residualM Lx Ly N =
      ∑ v ∈ evenCols Lx Ly,
        Matrix.vecMulVec (starVec Lx Ly N v + starVec Lx Ly N (v.1 + 1, v.2))
          (plaqVec Lx Ly N v + plaqVec Lx Ly N (v.1 + 1, v.2)) := by rfl

/-- `T_D * T_D^{-1} = 1` (L2293). -/
theorem dressingDMat_mul_inv : dressingDMat Lx Ly N * dressingDInvMat Lx Ly N = 1 := by
  rw [dressingDMat_def, dressingDInvMat_def]
  set S := ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v)
  have hnil : S * S = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [vecMulVec_mul_vecMulVec, plaqVec_dotProduct_starVec Lx Ly N, zero_smul]
  rw [sub_mul, one_mul, mul_add, mul_one, hnil, add_zero, add_sub_cancel_right]

/-- `T_D^{-1} * T_D = 1` (L2293). -/
theorem dressingDInvMat_mul : dressingDInvMat Lx Ly N * dressingDMat Lx Ly N = 1 := by
  rw [dressingDMat_def, dressingDInvMat_def]
  set S := ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v)
  have hnil : S * S = 0 := by
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [vecMulVec_mul_vecMulVec, plaqVec_dotProduct_starVec Lx Ly N, zero_smul]
  rw [add_mul, one_mul, mul_sub, mul_one, hnil, sub_zero, sub_add_cancel]

/-- Nilpotency `M^2 = 0` (L2356). -/
theorem residualM_mul_self : residualM Lx Ly N * residualM Lx Ly N = 0 := by
  rw [residualM_def, Finset.sum_mul]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [vecMulVec_mul_vecMulVec]
  have h0 : (plaqVec Lx Ly N v + plaqVec Lx Ly N (v.1 + 1, v.2)) ⬝ᵥ
      (starVec Lx Ly N w + starVec Lx Ly N (w.1 + 1, w.2)) = 0 := by
    simp [add_dotProduct, dotProduct_add, plaqVec_dotProduct_starVec Lx Ly N]
  rw [h0, zero_smul]

private lemma vecMulVec_mulVec {ι R : Type*} [Fintype ι] [CommRing R]
    (a b y : ι → R) : Matrix.vecMulVec a b *ᵥ y = (b ⬝ᵥ y) • a := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma plaqVec_dot_sharedVEdge (hLxE : Even Lx) {v : Coord Lx Ly}
    (hv : v ∈ evenCols Lx Ly) (u : Coord Lx Ly) :
    plaqVec Lx Ly N u ⬝ᵥ sharedVEdgeVec Lx Ly N v =
      if u = v then 1 else if u = (v.1 + 1, v.2) then -1 else 0 := by
  simp only [sharedVEdgeVec, dotProduct_single, mul_one, plaqVec_def, G2_vEdge]
  have hv_even : v.1.val % 2 = 0 := (mem_evenCols v).mp hv
  have hv1_odd : (v.1 + 1).val % 2 = 1 := by rw [val_add_one_of_even_col hLxE hv_even]; omega
  by_cases huv : u = v
  · subst huv
    have hne : u ≠ (u.1 + 1, u.2) := by
      intro h; have := congrArg (fun p : Coord Lx Ly ↦ p.1.val % 2) h; dsimp at this; omega
    simp [hne]
  · by_cases huv1 : u = (v.1 + 1, v.2)
    · subst huv1
      have hne : (v.1 + 1, v.2) ≠ v := huv
      simp [hne]
    · simp [huv, huv1]

/-- Involution property `T_R * T_R = 1` when `Even Lx` (L2296). -/
theorem dressingRMat_mul_self (hLxE : Even Lx) :
    dressingRMat Lx Ly N * dressingRMat Lx Ly N = 1 := by
  rw [dressingRMat_def]
  set SR := ∑ v ∈ evenCols Lx Ly,
    Matrix.vecMulVec (sharedVEdgeVec Lx Ly N v)
      (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2))
  have hSR2 : SR * SR = (2 : ZMod N) • SR := by
    simp only [SR, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.sum_eq_single v]
    · rw [vecMulVec_mul_vecMulVec, sub_dotProduct, plaqVec_dot_sharedVEdge Lx Ly N hLxE hv v,
        plaqVec_dot_sharedVEdge Lx Ly N hLxE hv (v.1 + 1, v.2)]
      have hne : (v.1 + 1, v.2) ≠ v := by
        have hv_even := (mem_evenCols v).mp hv
        have hv1 := val_add_one_of_even_col hLxE hv_even
        intro h; have := congrArg (fun p : Coord Lx Ly ↦ p.1.val) h; dsimp at this; omega
      simp [hne, show (1 : ZMod N) - -1 = 2 by ring]
    · intro w hw hne
      rw [vecMulVec_mul_vecMulVec, sub_dotProduct, plaqVec_dot_sharedVEdge Lx Ly N hLxE hv w,
        plaqVec_dot_sharedVEdge Lx Ly N hLxE hv (w.1 + 1, w.2)]
      have hv_even := (mem_evenCols v).mp hv
      have hw_even := (mem_evenCols w).mp hw
      have hv1 := val_add_one_of_even_col hLxE hv_even
      have hw1 := val_add_one_of_even_col hLxE hw_even
      have h1 : w ≠ v := hne
      have h2 : w ≠ (v.1 + 1, v.2) := by
        intro h; have := congrArg (fun p : Coord Lx Ly ↦ p.1.val % 2) h; dsimp at this; omega
      have h3 : (w.1 + 1, w.2) ≠ v := by
        intro h; have := congrArg (fun p : Coord Lx Ly ↦ p.1.val % 2) h; dsimp at this; omega
      have h4 : (w.1 + 1, w.2) ≠ (v.1 + 1, v.2) := fun h ↦ h1 <| Prod.ext
        (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
      simp [h1, h2, h3, h4]
    · intro h; exact absurd hv h
  rw [sub_mul, one_mul, mul_sub, mul_one, hSR2, show (2 : ZMod N) • SR = SR + SR by rw [two_smul]]
  abel

private lemma dressingRMat_mulVec_starVec (u : Coord Lx Ly) :
    dressingRMat Lx Ly N *ᵥ starVec Lx Ly N u = starVec Lx Ly N u := by
  rw [dressingRMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  have h0 : ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (sharedVEdgeVec Lx Ly N v)
        (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) *ᵥ starVec Lx Ly N u = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [vecMulVec_mulVec]
    simp [sub_dotProduct, plaqVec_dotProduct_starVec Lx Ly N]
  rw [h0, sub_zero]

private lemma dressingRMat_transpose_mulVec_plaqVec (hLxE : Even Lx) (u : Coord Lx Ly) :
    (dressingRMat Lx Ly N)ᵀ *ᵥ plaqVec Lx Ly N u = plaqVec Lx Ly N (pairSwap u) := by
  rw [dressingRMat_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.transpose_sum, Matrix.sum_mulVec]
  have hterm (v : Coord Lx Ly) (hv : v ∈ evenCols Lx Ly) :
      (Matrix.vecMulVec (sharedVEdgeVec Lx Ly N v)
        (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)))ᵀ *ᵥ plaqVec Lx Ly N u =
      (if u = v then (1 : ZMod N) else if u = (v.1 + 1, v.2) then -1 else 0) •
        (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [vecMulVec_transpose_eq, vecMulVec_mulVec, dotProduct_comm,
      plaqVec_dot_sharedVEdge Lx Ly N hLxE hv u]
  rw [Finset.sum_congr rfl hterm]
  by_cases hu : u ∈ evenCols Lx Ly
  · rw [Finset.sum_eq_single u]
    · simp [pairSwap_def, (mem_evenCols u).mp hu]
    · intro v hv hne
      have hv_even := (mem_evenCols v).mp hv
      have hu_even := (mem_evenCols u).mp hu
      have hv1 := val_add_one_of_even_col hLxE hv_even
      have h2 : u ≠ (v.1 + 1, v.2) := by
        intro h; have := congrArg (fun p : Coord Lx Ly ↦ p.1.val % 2) h; dsimp at this; omega
      simp [Ne.symm hne, h2]
    · intro h; exact absurd hu h
  · have hu_odd : u.1.val % 2 ≠ 0 := by rwa [mem_evenCols] at hu
    set v₀ : Coord Lx Ly := (u.1 - 1, u.2)
    have hv₀_mem : v₀ ∈ evenCols Lx Ly := by
      rw [mem_evenCols]; dsimp [v₀]; rw [val_sub_one_of_odd_col hu_odd]; omega
    have hu_eq : (v₀.1 + 1, v₀.2) = u := Prod.ext (by simp [v₀]) rfl
    rw [Finset.sum_eq_single v₀]
    · have hne : u ≠ v₀ := fun h ↦ hu (h ▸ hv₀_mem)
      rw [hu_eq]
      simp only [hne, ↓reduceIte, neg_smul, one_smul, sub_neg_eq_add, pairSwap_def, hu_odd]
      ext e; simp [v₀]
    · intro v hv hne
      have h1 : u ≠ v := fun h ↦ hu (h ▸ hv)
      have h2 : u ≠ (v.1 + 1, v.2) := fun h ↦ hne <| Prod.ext
        (by have := congrArg Prod.fst h; dsimp at this; simp [v₀, this])
        (by have := congrArg Prod.snd h; dsimp at this; simp [v₀, this])
      simp [h1, h2]
    · intro h; exact absurd hv₀_mem h

/-- Permutation matrix `P_σ` of `pairSwap`. -/
def pairSwapMat : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N) :=
  Matrix.of fun p q ↦ if p = pairSwap q then 1 else 0

private lemma pairSwapMat_mulVec (hLxE : Even Lx) (a : Coord Lx Ly → ZMod N) (p : Coord Lx Ly) :
    (pairSwapMat Lx Ly N *ᵥ a) p = a (pairSwap p) := by
  simp only [pairSwapMat, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (pairSwap p)]
  · simp [pairSwap_involutive hLxE]
  · intro q _ hq
    have hne : p ≠ pairSwap q := fun h ↦ hq (by rw [h, pairSwap_involutive hLxE])
    simp [hne]
  · simp

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympX_linear_add (z₁ z₂ : Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N (z₁ + z₂) = uemSympX Lx Ly N z₁ + uemSympX Lx Ly N z₂ := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympX_linear_sub (z₁ z₂ : Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N (z₁ - z₂) = uemSympX Lx Ly N z₁ - uemSympX Lx Ly N z₂ := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympX_linear_smul (c : ZMod N) (z : Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N (c • z) = c • uemSympX Lx Ly N z := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympX_linear_sum {α : Type*} (S : Finset α) (f : α → Edge Lx Ly → ZMod N) :
    uemSympX Lx Ly N (∑ a ∈ S, f a) = ∑ a ∈ S, uemSympX Lx Ly N (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext e; rcases e with q | q <;> simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, uemSympX_linear_add, ih, Finset.sum_insert ha]

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympZ_linear_add (x₁ x₂ : Edge Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (x₁ + x₂) = uemSympZ Lx Ly N x₁ + uemSympZ Lx Ly N x₂ := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympZ_linear_sub (x₁ x₂ : Edge Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (x₁ - x₂) = uemSympZ Lx Ly N x₁ - uemSympZ Lx Ly N x₂ := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympZ_linear_smul (c : ZMod N) (x : Edge Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (c • x) = c • uemSympZ Lx Ly N x := by
  ext e; rcases e with q | q <;> simp <;> ring

omit [NeZero Lx] [NeZero Ly] in
private lemma uemSympZ_linear_sum {α : Type*} (S : Finset α) (f : α → Edge Lx Ly → ZMod N) :
    uemSympZ Lx Ly N (∑ a ∈ S, f a) = ∑ a ∈ S, uemSympZ Lx Ly N (f a) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext e; rcases e with q | q <;> simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, uemSympZ_linear_add, ih, Finset.sum_insert ha]

private lemma uemSympX_plaqVec (p : Coord Lx Ly) :
    uemSympX Lx Ly N (plaqVec Lx Ly N p) = -starVec Lx Ly N p := by
  have h := uemSympX_neg_plaqVec Lx Ly N p
  have hneg : uemSympX Lx Ly N (-plaqVec Lx Ly N p) = -uemSympX Lx Ly N (plaqVec Lx Ly N p) := by
    have := uemSympX_linear_smul Lx Ly N (-1) (plaqVec Lx Ly N p)
    simpa using this
  rw [hneg] at h
  exact neg_eq_iff_eq_neg.mp h

private lemma sharedVEdge_dot_uemSympZ_sharedVEdge (hLxE : Even Lx)
    {v w : Coord Lx Ly} (hv : v ∈ evenCols Lx Ly) (hw : w ∈ evenCols Lx Ly) :
    sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N (sharedVEdgeVec Lx Ly N w) =
      if v = w then -1 else 0 := by
  rw [sharedVEdgeVec, single_dotProduct, one_mul, uemSympZ_vEdge, sharedVEdgeVec]
  simp only [Pi.single_apply, reduceCtorEq, Sum.inr.injEq, ↓reduceIte]
  have hv_even := (mem_evenCols v).mp hv
  have hw_even := (mem_evenCols w).mp hw
  have hv1 := val_add_one_of_even_col hLxE hv_even
  have hne2 : (v.1 + 1 + 1, v.2) ≠ (w.1 + 1, w.2) := by
    obtain ⟨m, rfl⟩ := hLxE
    intro h
    have h1 := congrArg (fun p : Coord (m + m) Ly ↦ p.1) h
    dsimp at h1
    have h2 : v.1 + 1 = w.1 := add_right_cancel h1
    have := congrArg ZMod.val h2
    omega
  simp only [hne2, ↓reduceIte]
  by_cases hvw : v = w
  · subst hvw; simp
  · have hne1 : (v.1 + 1, v.2) ≠ (w.1 + 1, w.2) := fun h ↦ hvw <| Prod.ext
      (add_right_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2
    simp [hvw, hne1]

private lemma bareV_sq_X_map_formula (x : Edge Lx Ly → ZMod N) :
    dressingRMat Lx Ly N *ᵥ uemSympX Lx Ly N ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N x) =
      dressingRMat Lx Ly N *ᵥ x +
      (∑ p : Coord Lx Ly, (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p) +
      ∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) := by
  have hstep1 : (dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N x =
      uemSympZ Lx Ly N x - ∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [dressingRMat_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.transpose_sum, Matrix.sum_mulVec]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vecMulVec_transpose_eq, vecMulVec_mulVec]
  rw [hstep1, uemSympX_linear_sub, uemSympX_uemSympZ, uemSympX_linear_sum]
  have hsumX : ∑ v ∈ evenCols Lx Ly,
      uemSympX Lx Ly N ((sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
        (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2))) =
      -∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [uemSympX_linear_smul, uemSympX_linear_sub, uemSympX_plaqVec, uemSympX_plaqVec]
    ext e; simp; ring
  have hG1G2 : G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x) =
      ∑ p : Coord Lx Ly, (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p := by
    ext e
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      starVec_def, plaqVec_def, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hsumX, sub_neg_eq_add, hG1G2, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_sum, Matrix.mulVec_sum]
  have hR1 : ∑ p : Coord Lx Ly,
      dressingRMat Lx Ly N *ᵥ ((plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p) =
      ∑ p : Coord Lx Ly, (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.mulVec_smul, dressingRMat_mulVec_starVec]
  have hR2 : ∑ v ∈ evenCols Lx Ly,
      dressingRMat Lx Ly N *ᵥ ((sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
        (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2))) =
      ∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_sub, dressingRMat_mulVec_starVec,
      dressingRMat_mulVec_starVec]
  rw [hR1, hR2]

private lemma bareV_sq_X_map_starVec (hLxE : Even Lx) (u : Coord Lx Ly) :
    dressingRMat Lx Ly N *ᵥ
      uemSympX Lx Ly N ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N (starVec Lx Ly N u)) =
      starVec Lx Ly N (pairSwap u) := by
  rw [uemSympZ_starVec, Matrix.mulVec_neg, dressingRMat_transpose_mulVec_plaqVec Lx Ly N hLxE,
    uemSympX_neg_plaqVec, dressingRMat_mulVec_starVec]

private lemma bareV_four_X_map (hLxE : Even Lx) (x : Edge Lx Ly → ZMod N) :
    let Φ : (Edge Lx Ly → ZMod N) → (Edge Lx Ly → ZMod N) := fun y ↦
      dressingRMat Lx Ly N *ᵥ uemSympX Lx Ly N ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N y)
    Φ (Φ x) = (1 + residualM Lx Ly N) *ᵥ x := by
  intro Φ
  have hΦ_add (y₁ y₂ : Edge Lx Ly → ZMod N) : Φ (y₁ + y₂) = Φ y₁ + Φ y₂ := by
    simp only [Φ, uemSympZ_linear_add, Matrix.mulVec_add, uemSympX_linear_add]
  have hΦ_sub (y₁ y₂ : Edge Lx Ly → ZMod N) : Φ (y₁ - y₂) = Φ y₁ - Φ y₂ := by
    simp only [Φ, uemSympZ_linear_sub, Matrix.mulVec_sub, uemSympX_linear_sub]
  have hΦ_smul (c : ZMod N) (y : Edge Lx Ly → ZMod N) : Φ (c • y) = c • Φ y := by
    simp only [Φ, uemSympZ_linear_smul, Matrix.mulVec_smul, uemSympX_linear_smul]
  have hΦ_zero : Φ 0 = 0 := by have := hΦ_smul 0 0; simpa using this
  have hΦ_sum (S : Finset (Coord Lx Ly)) (f : Coord Lx Ly → Edge Lx Ly → ZMod N) :
      Φ (∑ a ∈ S, f a) = ∑ a ∈ S, Φ (f a) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp [hΦ_zero]
    | insert a S ha ih => rw [Finset.sum_insert ha, hΦ_add, ih, Finset.sum_insert ha]
  have hΦx : Φ x = dressingRMat Lx Ly N *ᵥ x +
      (∑ p : Coord Lx Ly, (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p) +
      ∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) :=
    bareV_sq_X_map_formula Lx Ly N x
  rw [hΦx, hΦ_add, hΦ_add, hΦ_sum, hΦ_sum, show Φ (dressingRMat Lx Ly N *ᵥ x) = _ from
    bareV_sq_X_map_formula Lx Ly N (dressingRMat Lx Ly N *ᵥ x)]
  have hR2 : dressingRMat Lx Ly N *ᵥ (dressingRMat Lx Ly N *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, dressingRMat_mul_self Lx Ly N hLxE, Matrix.one_mulVec]
  have hB_Rx (p : Coord Lx Ly) :
      plaqVec Lx Ly N p ⬝ᵥ (dressingRMat Lx Ly N *ᵥ x) = plaqVec Lx Ly N (pairSwap p) ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      dressingRMat_transpose_mulVec_plaqVec Lx Ly N hLxE]
  have hE_Rx (v : Coord Lx Ly) (hv : v ∈ evenCols Lx Ly) :
      sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N (dressingRMat Lx Ly N *ᵥ x) =
        sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x +
          (plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) ⬝ᵥ x := by
    have hRx : dressingRMat Lx Ly N *ᵥ x =
        x - ∑ w ∈ evenCols Lx Ly,
          ((plaqVec Lx Ly N w - plaqVec Lx Ly N (w.1 + 1, w.2)) ⬝ᵥ x) •
            sharedVEdgeVec Lx Ly N w := by
      rw [dressingRMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
      congr 1
      exact Finset.sum_congr rfl fun w _ ↦ vecMulVec_mulVec _ _ _
    rw [hRx, uemSympZ_linear_sub, dotProduct_sub, uemSympZ_linear_sum, dotProduct_sum]
    have hsum : ∑ w ∈ evenCols Lx Ly,
        sharedVEdgeVec Lx Ly N v ⬝ᵥ
          uemSympZ Lx Ly N (((plaqVec Lx Ly N w - plaqVec Lx Ly N (w.1 + 1, w.2)) ⬝ᵥ x) •
            sharedVEdgeVec Lx Ly N w) =
        -((plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) ⬝ᵥ x) := by
      rw [Finset.sum_eq_single v]
      · rw [uemSympZ_linear_smul, dotProduct_smul,
          sharedVEdge_dot_uemSympZ_sharedVEdge Lx Ly N hLxE hv hv]
        simp
      · intro w hw hne
        rw [uemSympZ_linear_smul, dotProduct_smul,
          sharedVEdge_dot_uemSympZ_sharedVEdge Lx Ly N hLxE hv hw]
        simp [Ne.symm hne]
      · intro h; exact absurd hv h
    rw [hsum, sub_neg_eq_add]
  have hΦ_star (u : Coord Lx Ly) : Φ (starVec Lx Ly N u) = starVec Lx Ly N (pairSwap u) :=
    bareV_sq_X_map_starVec Lx Ly N hLxE u
  have hΦ_S1 : ∑ p : Coord Lx Ly, Φ ((plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N p) =
      ∑ p : Coord Lx Ly, (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N (pairSwap p) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [hΦ_smul, hΦ_star]
  have hΦ_S2 : ∑ v ∈ evenCols Lx Ly,
      Φ ((sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
        (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2))) =
      -∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hΦ_smul, hΦ_sub, hΦ_star, hΦ_star]
    have hpv : pairSwap v = (v.1 + 1, v.2) := by simp [pairSwap_def, (mem_evenCols v).mp hv]
    have hpv1 : pairSwap (v.1 + 1, v.2) = v := by rw [← hpv, pairSwap_involutive hLxE]
    rw [hpv, hpv1]
    ext e; simp; ring
  have hE_split : ∑ v ∈ evenCols Lx Ly,
      (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N (dressingRMat Lx Ly N *ᵥ x)) •
        (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) =
      (∑ v ∈ evenCols Lx Ly,
        (sharedVEdgeVec Lx Ly N v ⬝ᵥ uemSympZ Lx Ly N x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2))) +
      ∑ v ∈ evenCols Lx Ly,
        ((plaqVec Lx Ly N v - plaqVec Lx Ly N (v.1 + 1, v.2)) ⬝ᵥ x) •
          (starVec Lx Ly N v - starVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ by rw [hE_Rx v hv, add_smul]
  rw [hR2, hΦ_S1, hΦ_S2, hE_split]
  simp_rw [hB_Rx]
  have hsplit_univ (g : Coord Lx Ly → Edge Lx Ly → ZMod N) :
      ∑ p : Coord Lx Ly, g p = ∑ v ∈ evenCols Lx Ly, (g v + g (v.1 + 1, v.2)) := by
    have hdisj : Disjoint (evenCols Lx Ly) ((evenCols Lx Ly).image pairSwap) := by
      rw [Finset.disjoint_left]
      intro u hu him
      rw [Finset.mem_image] at him
      obtain ⟨v, hv, rfl⟩ := him
      exact pairSwap_not_mem_evenCols hLxE hv hu
    have hunion : evenCols Lx Ly ∪ (evenCols Lx Ly).image pairSwap = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
      by_cases hu : u ∈ evenCols Lx Ly
      · exact Or.inl hu
      · refine Or.inr ⟨pairSwap u, ?_, pairSwap_involutive hLxE u⟩
        have hu_odd : u.1.val % 2 ≠ 0 := by rwa [mem_evenCols] at hu
        simp only [mem_evenCols, pairSwap_def, hu_odd, ↓reduceIte]
        rw [val_sub_one_of_odd_col hu_odd]; omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h ↦ by
      have := congrArg pairSwap h; simpa [pairSwap_involutive hLxE] using this),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [pairSwap_def, (mem_evenCols v).mp hv, ↓reduceIte]
  have hM_mulVec : residualM Lx Ly N *ᵥ x =
      ∑ v ∈ evenCols Lx Ly,
        ((plaqVec Lx Ly N v + plaqVec Lx Ly N (v.1 + 1, v.2)) ⬝ᵥ x) •
          (starVec Lx Ly N v + starVec Lx Ly N (v.1 + 1, v.2)) := by
    rw [residualM_def, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun v _ ↦ vecMulVec_mulVec _ _ _
  rw [Matrix.add_mulVec, Matrix.one_mulVec, hM_mulVec]
  have h1 := hsplit_univ fun p ↦ (plaqVec Lx Ly N (pairSwap p) ⬝ᵥ x) • starVec Lx Ly N p
  have h2 := hsplit_univ fun p ↦ (plaqVec Lx Ly N p ⬝ᵥ x) • starVec Lx Ly N (pairSwap p)
  rw [h1, h2]
  ext e
  simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.sub_apply]
  have hcancel : ∀ a b c d f : ZMod N, a + b + (c + d) + f + -c = a + (b + d + f) := by
    intro a b c d f; ring
  rw [hcancel, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hpv : pairSwap v = (v.1 + 1, v.2) := by simp [pairSwap_def, (mem_evenCols v).mp hv]
  have hpv1 : pairSwap (v.1 + 1, v.2) = v := by rw [← hpv, pairSwap_involutive hLxE]
  simp only [hpv, hpv1, sub_dotProduct, add_dotProduct]
  ring

end Matrices

section Unitaries

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Clifford dressing unitary `D` (`D |q⟩ = |T_D q⟩`, L2280). -/
noncomputable def dressingD : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  cssPermUnitary (dressingDInvMat Lx Ly N)ᵀ (dressingDMat Lx Ly N)ᵀ
    (by rw [← Matrix.transpose_mul, dressingDMat_mul_inv, Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, dressingDInvMat_mul, Matrix.transpose_one])

/-- Clifford dressing unitary `R` (`R |q⟩ = |T_R q⟩`, L2280). -/
noncomputable def dressingR (hLxE : Even Lx) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  cssPermUnitary (dressingRMat Lx Ly N)ᵀ (dressingRMat Lx Ly N)ᵀ
    (by rw [← Matrix.transpose_mul, dressingRMat_mul_self Lx Ly N hLxE, Matrix.transpose_one])
    (by rw [← Matrix.transpose_mul, dressingRMat_mul_self Lx Ly N hLxE, Matrix.transpose_one])

/-- Bare composition `V := R U_{em}` (Sec. C.2, L2331). -/
noncomputable def bareV (hLxE : Even Lx) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  dressingR Lx Ly N hLxE * explicitUem Lx Ly N

/-- Order-four Clifford $e$-$m$ exchange unitary `W := R U_{em} D` (L2229). -/
noncomputable def orderFourW (hLxE : Even Lx) : Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  bareV Lx Ly N hLxE * dressingD Lx Ly N

/-- Definitional formula for `dressingD`. -/
theorem dressingD_coe :
    (dressingD Lx Ly N).1 = cssPermMat (dressingDMat Lx Ly N)ᵀ := by
  rw [dressingD, cssPermUnitary_coe]

/-- Definitional formula for `dressingR`. -/
theorem dressingR_coe (hLxE : Even Lx) :
    (dressingR Lx Ly N hLxE).1 = cssPermMat (dressingRMat Lx Ly N)ᵀ := by
  rw [dressingR, cssPermUnitary_coe]

/-- Definitional formula for `orderFourW`. -/
theorem orderFourW_def (hLxE : Even Lx) :
    orderFourW Lx Ly N hLxE = dressingR Lx Ly N hLxE * explicitUem Lx Ly N * dressingD Lx Ly N := by
  rfl

/-- `dressingD` is range-`4` local Clifford. -/
theorem isLocalClifford_dressingD : IsLocalClifford 4 (dressingD Lx Ly N) := by
  have hloc_sum (e₁ e₂ : Edge Lx Ly)
      (hne : (∑ v ∈ evenCols Lx Ly,
        Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v)) e₁ e₂ ≠ 0) :
      siteDist (Site.edge e₁) (Site.edge e₂) ≤ 4 := by
    rw [Matrix.sum_apply] at hne
    obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [Matrix.vecMulVec_apply] at hv
    have h1 := G1_locality Lx Ly N (by simpa [starVec_def] using left_ne_zero_of_mul hv)
    have h2 := siteDist_vertex_plaq v
    have h3 := G2_locality Lx Ly N (by simpa [plaqVec_def] using right_ne_zero_of_mul hv)
    rw [siteDist_comm] at h3
    have htri1 := siteDist_triangle (Site.edge e₁) (Site.vertex v) (Site.edge e₂)
    have htri2 := siteDist_triangle (Site.vertex v) (Site.plaq v) (Site.edge e₂)
    omega
  refine isLocalClifford_cssPermUnitary _ _ _ _ ?_ ?_ <;>
  · rw [isLocalEdgeMap_def]; intro e₁ e₂ hne
    by_cases he : e₁ = e₂
    · subst he; simp
    · simp only [dressingDMat_def, dressingDInvMat_def, Matrix.transpose_apply,
        Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Ne.symm he, ↓reduceIte,
        zero_sub, zero_add, neg_ne_zero] at hne
      rw [siteDist_comm]
      exact hloc_sum e₂ e₁ hne

/-- `dressingR` is range-`2` local Clifford. -/
theorem isLocalClifford_dressingR (hLxE : Even Lx) :
    IsLocalClifford 2 (dressingR Lx Ly N hLxE) := by
  have hloc : IsLocalEdgeMap 2 (dressingRMat Lx Ly N)ᵀ := by
    rw [isLocalEdgeMap_def]; intro e₁ e₂ hne
    by_cases he : e₁ = e₂
    · subst he; simp
    · simp only [dressingRMat_def, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
        Ne.symm he, ↓reduceIte, zero_sub, neg_ne_zero, Matrix.sum_apply] at hne
      obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      rw [Matrix.vecMulVec_apply, sharedVEdgeVec, Pi.single_apply] at hv
      have he2 : e₂ = vEdge (v.1 + 1, v.2) := by
        by_contra hc; simp [hc] at hv
      subst he2
      have hne_p : plaqVec Lx Ly N v e₁ ≠ 0 ∨ plaqVec Lx Ly N (v.1 + 1, v.2) e₁ ≠ 0 := by
        by_contra hc; push Not at hc; simp [hc.1, hc.2] at hv
      rcases hne_p with hp | hp
      · have h1 := G2_locality Lx Ly N (by simpa [plaqVec_def] using hp)
        have h2 := siteDist_plaq_vEdge_right v
        exact (siteDist_triangle _ (Site.plaq v) _).trans (by omega)
      · have h1 := G2_locality Lx Ly N (by simpa [plaqVec_def] using hp)
        have h2 := siteDist_plaq_vEdge (v.1 + 1, v.2)
        exact (siteDist_triangle _ (Site.plaq (v.1 + 1, v.2)) _).trans (by omega)
  exact isLocalClifford_cssPermUnitary _ _ _ _ hloc hloc

/-- `orderFourW` is range-`12` local Clifford. -/
theorem isLocalClifford_orderFourW (hLxE : Even Lx) :
    IsLocalClifford 12 (orderFourW Lx Ly N hLxE) := by
  rw [orderFourW_def]
  exact ((isLocalClifford_dressingR Lx Ly N hLxE).mul
    (isLocalClifford_explicitUem Lx Ly N)).mul (isLocalClifford_dressingD Lx Ly N)

/-- `dressingD` fixes every `starFamily a`. -/
theorem dressingD_conj_starFamily (a : Coord Lx Ly → ZMod N) :
    (dressingD Lx Ly N).1 * starFamily Lx Ly N a * (dressingD Lx Ly N).1ᴴ =
      starFamily Lx Ly N a := by
  rw [starFamily_def, dressingD, cssPermUnitary_conj_pauliZX, Matrix.mulVec_zero,
    Matrix.transpose_transpose]
  congr 1
  rw [dressingDMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sum_mulVec]
  have h0 : ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v) *ᵥ (G1 Lx Ly N *ᵥ a) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [vecMulVec_mulVec]
    have hd : plaqVec Lx Ly N v ⬝ᵥ (G1 Lx Ly N *ᵥ a) = 0 := by
      have : plaqVec Lx Ly N v ⬝ᵥ (G1 Lx Ly N *ᵥ a) = ((G2 Lx Ly N)ᵀ *ᵥ (G1 Lx Ly N *ᵥ a)) v := by
        simp [Matrix.mulVec, dotProduct, plaqVec_def]
      rw [this, Matrix.mulVec_mulVec, G2_transpose_mul_G1, Matrix.zero_mulVec, Pi.zero_apply]
    rw [hd, zero_smul]
  rw [h0, sub_zero]

/-- `dressingD` fixes every `plaqFamily b`. -/
theorem dressingD_conj_plaqFamily (b : Coord Lx Ly → ZMod N) :
    (dressingD Lx Ly N).1 * plaqFamily Lx Ly N b * (dressingD Lx Ly N).1ᴴ =
      plaqFamily Lx Ly N b := by
  rw [plaqFamily_def, dressingD, cssPermUnitary_conj_pauliZX, Matrix.mulVec_zero]
  congr 1
  rw [dressingDInvMat_def, Matrix.transpose_add, Matrix.transpose_one, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.transpose_sum, Matrix.sum_mulVec]
  have h0 : ∑ v ∈ evenCols Lx Ly,
      (Matrix.vecMulVec (starVec Lx Ly N v) (plaqVec Lx Ly N v))ᵀ *ᵥ (-(G2 Lx Ly N *ᵥ b)) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [vecMulVec_transpose_eq, vecMulVec_mulVec]
    have hd : starVec Lx Ly N v ⬝ᵥ (-(G2 Lx Ly N *ᵥ b)) = 0 := by
      have : starVec Lx Ly N v ⬝ᵥ (-(G2 Lx Ly N *ᵥ b)) =
          ((G1 Lx Ly N)ᵀ *ᵥ (-(G2 Lx Ly N *ᵥ b))) v := by
        simp [Matrix.mulVec, dotProduct, starVec_def]
      rw [this, Matrix.mulVec_neg, Matrix.mulVec_mulVec, G1_transpose_mul_G2, Matrix.zero_mulVec,
        neg_zero, Pi.zero_apply]
    rw [hd, zero_smul]
  rw [h0, add_zero]

/-- Exact stabilizer conjugation by `bareV := R U_{em}`: `V A_v^{(1)} Vᴴ = B_{p(σ(v))}^{(-1)}`. -/
theorem bareV_conj_starFamily (hLxE : Even Lx) (a : Coord Lx Ly → ZMod N) :
    (bareV Lx Ly N hLxE).1 * starFamily Lx Ly N a * (bareV Lx Ly N hLxE).1ᴴ =
      plaqFamily Lx Ly N (pairSwapMat Lx Ly N *ᵥ a) := by
  rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
  have hassoc :
      ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * starFamily Lx Ly N a *
        ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
      (dressingR Lx Ly N hLxE).1 *
        ((explicitUem Lx Ly N).1 * starFamily Lx Ly N a * (explicitUem Lx Ly N).1ᴴ) *
        (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_conj_starFamily, plaqFamily_def, plaqFamily_def, dressingR,
    cssPermUnitary_conj_pauliZX, Matrix.mulVec_zero]
  congr 1
  rw [Matrix.mulVec_neg]
  congr 1
  have hG2 : G2 Lx Ly N *ᵥ a = ∑ u : Coord Lx Ly, a u • plaqVec Lx Ly N u := by
    ext e; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, plaqVec_def, mul_comm]
  have hG2' : G2 Lx Ly N *ᵥ (pairSwapMat Lx Ly N *ᵥ a) =
      ∑ u : Coord Lx Ly, a u • plaqVec Lx Ly N (pairSwap u) := by
    have hp : pairSwapMat Lx Ly N *ᵥ a = fun u ↦ a (pairSwap u) := by
      ext u; exact pairSwapMat_mulVec Lx Ly N hLxE a u
    rw [hp]
    ext e
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      plaqVec_def]
    refine Fintype.sum_equiv ⟨pairSwap, pairSwap, pairSwap_involutive hLxE,
      pairSwap_involutive hLxE⟩ _ _ fun u ↦ ?_
    simp [pairSwap_involutive hLxE, mul_comm]
  rw [hG2, hG2', Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mulVec_smul, dressingRMat_transpose_mulVec_plaqVec Lx Ly N hLxE]

/-- Exact stabilizer conjugation by `bareV := R U_{em}`: `V B_{p(v)}^{(-1)} Vᴴ = A_v^{(1)}`. -/
theorem bareV_conj_plaqFamily (hLxE : Even Lx) (b : Coord Lx Ly → ZMod N) :
    (bareV Lx Ly N hLxE).1 * plaqFamily Lx Ly N b * (bareV Lx Ly N hLxE).1ᴴ =
      starFamily Lx Ly N b := by
  rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
  have hassoc :
      ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * plaqFamily Lx Ly N b *
        ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
      (dressingR Lx Ly N hLxE).1 *
        ((explicitUem Lx Ly N).1 * plaqFamily Lx Ly N b * (explicitUem Lx Ly N).1ᴴ) *
        (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
  rw [hassoc, explicitUem_conj_plaqFamily, starFamily_def, dressingR,
    cssPermUnitary_conj_pauliZX, Matrix.mulVec_zero, Matrix.transpose_transpose]
  congr 1
  have hG1 : G1 Lx Ly N *ᵥ b = ∑ u : Coord Lx Ly, b u • starVec Lx Ly N u := by
    ext e; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, starVec_def, mul_comm]
  rw [hG1, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.mulVec_smul, dressingRMat_mulVec_starVec]

/-- Exact stabilizer exchange of `orderFourW` (L2242). -/
theorem orderFourW_conj_starFamily (hLxE : Even Lx) (a : Coord Lx Ly → ZMod N) :
    (orderFourW Lx Ly N hLxE).1 * starFamily Lx Ly N a * (orderFourW Lx Ly N hLxE).1ᴴ =
      plaqFamily Lx Ly N (pairSwapMat Lx Ly N *ᵥ a) := by
  rw [orderFourW, Submonoid.coe_mul, conjTranspose_mul]
  have hassoc :
      ((bareV Lx Ly N hLxE).1 * (dressingD Lx Ly N).1) * starFamily Lx Ly N a *
        ((dressingD Lx Ly N).1ᴴ * (bareV Lx Ly N hLxE).1ᴴ) =
      (bareV Lx Ly N hLxE).1 *
        ((dressingD Lx Ly N).1 * starFamily Lx Ly N a * (dressingD Lx Ly N).1ᴴ) *
        (bareV Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
  rw [hassoc, dressingD_conj_starFamily, bareV_conj_starFamily]

/-- Exact stabilizer exchange of `orderFourW` (L2244). -/
theorem orderFourW_conj_plaqFamily (hLxE : Even Lx) (b : Coord Lx Ly → ZMod N) :
    (orderFourW Lx Ly N hLxE).1 * plaqFamily Lx Ly N b * (orderFourW Lx Ly N hLxE).1ᴴ =
      starFamily Lx Ly N b := by
  rw [orderFourW, Submonoid.coe_mul, conjTranspose_mul]
  have hassoc :
      ((bareV Lx Ly N hLxE).1 * (dressingD Lx Ly N).1) * plaqFamily Lx Ly N b *
        ((dressingD Lx Ly N).1ᴴ * (bareV Lx Ly N hLxE).1ᴴ) =
      (bareV Lx Ly N hLxE).1 *
        ((dressingD Lx Ly N).1 * plaqFamily Lx Ly N b * (dressingD Lx Ly N).1ᴴ) *
        (bareV Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
  rw [hassoc, dressingD_conj_plaqFamily, bareV_conj_plaqFamily]

/-- `orderFourW` is a general $\mathbb{Z}_N$ $e$-$m$ exchanging symmetry (Definition 2) with
locality range `12`. -/
theorem orderFourW_isZNEMSymmetry (hLxE : Even Lx) :
    IsZNEMSymmetry 12 (orderFourW Lx Ly N hLxE) := by
  have hP2 : pairSwapMat Lx Ly N * pairSwapMat Lx Ly N = 1 := by
    ext p q
    simp only [Matrix.mul_apply, pairSwapMat, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (pairSwap p)]
    · simp only [pairSwap_involutive hLxE, ↓reduceIte, one_mul]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : pairSwap p ≠ pairSwap q := fun h ↦ hpq <| by
          have := congrArg pairSwap h; simpa [pairSwap_involutive hLxE] using this
        simp [hpq, hne]
    · intro r _ hr
      have hne : p ≠ pairSwap r := fun h ↦ hr (by rw [h, pairSwap_involutive hLxE])
      simp [hne]
    · simp
  have hPloc : IsLocalOpMap 12 (pairSwapMat Lx Ly N) := by
    rw [isLocalOpMap_def]; intro p q hne
    have hpq : p = pairSwap q := by
      by_contra hc; simp [pairSwapMat, hc] at hne
    subst hpq
    exact (siteDist_plaq_pairSwap q).trans (by omega)
  have h1loc : IsLocalOpMap 12 (1 : Matrix (Coord Lx Ly) (Coord Lx Ly) (ZMod N)) := by
    rw [isLocalOpMap_def]; intro p q hne
    have hpq : p = q := by by_contra hc; exact hne (Matrix.one_apply_ne hc)
    subst hpq; simp
  have hP1 : pairSwapMat Lx Ly N *ᵥ (fun _ ↦ (1 : ZMod N)) = fun _ ↦ 1 := by
    ext p; rw [pairSwapMat_mulVec Lx Ly N hLxE]
  rw [isZNEMSymmetry_def]
  exact ⟨isLocalClifford_orderFourW Lx Ly N hLxE,
    pairSwapMat Lx Ly N, pairSwapMat Lx Ly N, 1, 1,
    hP2, hP2, one_mul 1, one_mul 1, hPloc, hPloc, h1loc, h1loc,
    hP1, by simp,
    orderFourW_conj_starFamily Lx Ly N hLxE,
    fun b ↦ by simpa using orderFourW_conj_plaqFamily Lx Ly N hLxE b⟩

/-- Exact conjugation of `quditX x` by `(bareV)^4` (L2360). -/
theorem bareV_pow_four_conj_quditX (hLxE : Even Lx) (x : Edge Lx Ly → ZMod N) :
    ((bareV Lx Ly N hLxE).1 ^ 4) * quditX x * ((bareV Lx Ly N hLxE).1 ^ 4)ᴴ =
      quditX ((1 + residualM Lx Ly N) *ᵥ x) := by
  have hV_X (y : Edge Lx Ly → ZMod N) :
      (bareV Lx Ly N hLxE).1 * quditX y * (bareV Lx Ly N hLxE).1ᴴ =
        quditZ ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N y) := by
    rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
    have hassoc :
        ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * quditX y *
          ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
        (dressingR Lx Ly N hLxE).1 *
          ((explicitUem Lx Ly N).1 * quditX y * (explicitUem Lx Ly N).1ᴴ) *
          (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    have hU : (explicitUem Lx Ly N).1 * quditX y * (explicitUem Lx Ly N).1ᴴ =
        quditZ (uemSympZ Lx Ly N y) := by
      have := explicitUem_conj_pauliZX_exact Lx Ly N 0 y
      have hX0 : uemSympX Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
        ext e; rcases e with q | q <;> simp
      simpa [pauliZX_zero_left, pauliZX_zero_right, hX0] using this
    rw [hassoc, hU, dressingR, cssPermUnitary_conj_quditZ]
  have hV_Z (z : Edge Lx Ly → ZMod N) :
      (bareV Lx Ly N hLxE).1 * quditZ z * (bareV Lx Ly N hLxE).1ᴴ =
        quditX (dressingRMat Lx Ly N *ᵥ uemSympX Lx Ly N z) := by
    rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
    have hassoc :
        ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * quditZ z *
          ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
        (dressingR Lx Ly N hLxE).1 *
          ((explicitUem Lx Ly N).1 * quditZ z * (explicitUem Lx Ly N).1ᴴ) *
          (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    have hU : (explicitUem Lx Ly N).1 * quditZ z * (explicitUem Lx Ly N).1ᴴ =
        quditX (uemSympX Lx Ly N z) := by
      have := explicitUem_conj_pauliZX_exact Lx Ly N z 0
      have hZ0 : uemSympZ Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
        ext e; rcases e with q | q <;> simp
      simpa [pauliZX_zero_left, pauliZX_zero_right, hZ0] using this
    rw [hassoc, hU, dressingR, cssPermUnitary_conj_quditX, Matrix.transpose_transpose]
  have hV2_X (y : Edge Lx Ly → ZMod N) :
      ((bareV Lx Ly N hLxE).1 ^ 2) * quditX y * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ =
        quditX (dressingRMat Lx Ly N *ᵥ
          uemSympX Lx Ly N ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N y)) := by
    rw [sq, conjTranspose_mul]
    have hassoc :
        ((bareV Lx Ly N hLxE).1 * (bareV Lx Ly N hLxE).1) * quditX y *
          ((bareV Lx Ly N hLxE).1ᴴ * (bareV Lx Ly N hLxE).1ᴴ) =
        (bareV Lx Ly N hLxE).1 *
          ((bareV Lx Ly N hLxE).1 * quditX y * (bareV Lx Ly N hLxE).1ᴴ) *
          (bareV Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    rw [hassoc, hV_X, hV_Z]
  rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, conjTranspose_mul]
  have hassoc :
      ((bareV Lx Ly N hLxE).1 ^ 2 * (bareV Lx Ly N hLxE).1 ^ 2) * quditX x *
        (((bareV Lx Ly N hLxE).1 ^ 2)ᴴ * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ) =
      (bareV Lx Ly N hLxE).1 ^ 2 *
        ((bareV Lx Ly N hLxE).1 ^ 2 * quditX x * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ) *
        ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ := by simp only [Matrix.mul_assoc]
  rw [hassoc, hV2_X, hV2_X]
  exact congrArg quditX (bareV_four_X_map Lx Ly N hLxE x)

/-- Exact conjugation of `quditZ z` by `(bareV)^4` (L2362), deduced cleanly via symplectic
preservation from `bareV_pow_four_conj_quditX`. -/
theorem bareV_pow_four_conj_quditZ (hLxE : Even Lx) (z : Edge Lx Ly → ZMod N) :
    ((bareV Lx Ly N hLxE).1 ^ 4) * quditZ z * ((bareV Lx Ly N hLxE).1 ^ 4)ᴴ =
      quditZ ((1 - (residualM Lx Ly N)ᵀ) *ᵥ z) := by
  have hV_X (y : Edge Lx Ly → ZMod N) :
      (bareV Lx Ly N hLxE).1 * quditX y * (bareV Lx Ly N hLxE).1ᴴ =
        quditZ ((dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N y) := by
    rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
    have hassoc :
        ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * quditX y *
          ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
        (dressingR Lx Ly N hLxE).1 *
          ((explicitUem Lx Ly N).1 * quditX y * (explicitUem Lx Ly N).1ᴴ) *
          (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    have hU : (explicitUem Lx Ly N).1 * quditX y * (explicitUem Lx Ly N).1ᴴ =
        quditZ (uemSympZ Lx Ly N y) := by
      have := explicitUem_conj_pauliZX_exact Lx Ly N 0 y
      have hX0 : uemSympX Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
        ext e; rcases e with q | q <;> simp
      simpa [pauliZX_zero_left, pauliZX_zero_right, hX0] using this
    rw [hassoc, hU, dressingR, cssPermUnitary_conj_quditZ]
  have hV_Z (w : Edge Lx Ly → ZMod N) :
      (bareV Lx Ly N hLxE).1 * quditZ w * (bareV Lx Ly N hLxE).1ᴴ =
        quditX (dressingRMat Lx Ly N *ᵥ uemSympX Lx Ly N w) := by
    rw [bareV, Submonoid.coe_mul, conjTranspose_mul]
    have hassoc :
        ((dressingR Lx Ly N hLxE).1 * (explicitUem Lx Ly N).1) * quditZ w *
          ((explicitUem Lx Ly N).1ᴴ * (dressingR Lx Ly N hLxE).1ᴴ) =
        (dressingR Lx Ly N hLxE).1 *
          ((explicitUem Lx Ly N).1 * quditZ w * (explicitUem Lx Ly N).1ᴴ) *
          (dressingR Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    have hU : (explicitUem Lx Ly N).1 * quditZ w * (explicitUem Lx Ly N).1ᴴ =
        quditX (uemSympX Lx Ly N w) := by
      have := explicitUem_conj_pauliZX_exact Lx Ly N w 0
      have hZ0 : uemSympZ Lx Ly N (0 : Edge Lx Ly → ZMod N) = 0 := by
        ext e; rcases e with q | q <;> simp
      simpa [pauliZX_zero_left, pauliZX_zero_right, hZ0] using this
    rw [hassoc, hU, dressingR, cssPermUnitary_conj_quditX, Matrix.transpose_transpose]
  let Ψ : (Edge Lx Ly → ZMod N) → (Edge Lx Ly → ZMod N) := fun w ↦
    (dressingRMat Lx Ly N)ᵀ *ᵥ uemSympZ Lx Ly N
      (dressingRMat Lx Ly N *ᵥ uemSympX Lx Ly N w)
  have hV4_Z : ((bareV Lx Ly N hLxE).1 ^ 4) * quditZ z * ((bareV Lx Ly N hLxE).1 ^ 4)ᴴ =
      quditZ (Ψ (Ψ z)) := by
    have hV2_Z (w : Edge Lx Ly → ZMod N) :
        ((bareV Lx Ly N hLxE).1 ^ 2) * quditZ w * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ =
          quditZ (Ψ w) := by
      rw [sq, conjTranspose_mul]
      have hassoc :
          ((bareV Lx Ly N hLxE).1 * (bareV Lx Ly N hLxE).1) * quditZ w *
            ((bareV Lx Ly N hLxE).1ᴴ * (bareV Lx Ly N hLxE).1ᴴ) =
          (bareV Lx Ly N hLxE).1 *
            ((bareV Lx Ly N hLxE).1 * quditZ w * (bareV Lx Ly N hLxE).1ᴴ) *
            (bareV Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
      rw [hassoc, hV_Z, hV_X]
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, conjTranspose_mul]
    have hassoc :
        ((bareV Lx Ly N hLxE).1 ^ 2 * (bareV Lx Ly N hLxE).1 ^ 2) * quditZ z *
          (((bareV Lx Ly N hLxE).1 ^ 2)ᴴ * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ) =
        (bareV Lx Ly N hLxE).1 ^ 2 *
          ((bareV Lx Ly N hLxE).1 ^ 2 * quditZ z * ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ) *
          ((bareV Lx Ly N hLxE).1 ^ 2)ᴴ := by simp only [Matrix.mul_assoc]
    rw [hassoc, hV2_Z, hV2_Z]
  rw [hV4_Z]
  congr 1
  have hCl : IsClifford ((bareV Lx Ly N hLxE) ^ 4) :=
    (((isLocalClifford_dressingR Lx Ly N hLxE).mul
      (isLocalClifford_explicitUem Lx Ly N)).pow 4).isClifford
  have hmapZ : hCl.symplecticMap (z, 0) = (Ψ (Ψ z), 0) :=
    (hCl.symplecticMap_eq_iff z 0 (Ψ (Ψ z)) 0).mpr ⟨1, norm_one, by
      simpa [pauliZX_zero_right] using hV4_Z⟩
  have hmapX (x : Edge Lx Ly → ZMod N) :
      hCl.symplecticMap (0, x) = (0, (1 + residualM Lx Ly N) *ᵥ x) :=
    (hCl.symplecticMap_eq_iff 0 x 0 ((1 + residualM Lx Ly N) *ᵥ x)).mpr ⟨1, norm_one, by
      simpa [pauliZX_zero_left] using bareV_pow_four_conj_quditX Lx Ly N hLxE x⟩
  have hdot (y : Edge Lx Ly → ZMod N) :
      Ψ (Ψ z) ⬝ᵥ y = ((1 - (residualM Lx Ly N)ᵀ) *ᵥ z) ⬝ᵥ y := by
    have hsymp :=
      hCl.symplecticMap_preserves_symplecticForm (z, 0) (0, (1 - residualM Lx Ly N) *ᵥ y)
    rw [hmapZ, hmapX] at hsymp
    simp only [symplecticForm_def, zero_dotProduct, sub_zero] at hsymp
    have hinv : (1 + residualM Lx Ly N) * (1 - residualM Lx Ly N) = 1 := by
      rw [add_mul, one_mul, mul_sub, mul_one, residualM_mul_self, sub_zero, sub_add_cancel]
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at hsymp
    rw [hsymp, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_sub,
      Matrix.transpose_one]
  ext e
  have := hdot (Pi.single e 1)
  simpa [dotProduct_single] using this

private lemma bareV_conj_starProj (hLxE : Even Lx) (v : Coord Lx Ly) (a : ZMod N) :
    (bareV Lx Ly N hLxE).1 * starProj Lx Ly N v a * (bareV Lx Ly N hLxE).1ᴴ =
      plaqProj Lx Ly N (pairSwap v) (-a) := by
  rw [starProj_def, plaqProj_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun r ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← starFamily_single, bareV_conj_starFamily Lx Ly N hLxE]
  have hP : pairSwapMat Lx Ly N *ᵥ Pi.single v r = Pi.single (pairSwap v) r := by
    ext p; rw [pairSwapMat_mulVec Lx Ly N hLxE, Pi.single_apply, Pi.single_apply]
    by_cases h : pairSwap p = v
    · have hp : p = pairSwap v := by rw [← h, pairSwap_involutive hLxE]
      simp [hp, pairSwap_involutive hLxE]
    · have hp : p ≠ pairSwap v := fun hp ↦ h (by rw [hp, pairSwap_involutive hLxE])
      simp [h, hp]
  rw [hP, plaqFamily_single]
  simp only [Equiv.neg_apply]
  congr 2; ring

private lemma bareV_conj_plaqProj (hLxE : Even Lx) (p : Coord Lx Ly) (b : ZMod N) :
    (bareV Lx Ly N hLxE).1 * plaqProj Lx Ly N p b * (bareV Lx Ly N hLxE).1ᴴ =
      starProj Lx Ly N p (-b) := by
  rw [plaqProj_def, starProj_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun s ↦ ?_
  have hps : plaqOp Lx Ly N p s = plaqFamily Lx Ly N (Pi.single p (-s)) := by
    rw [plaqFamily_single, neg_neg]
  rw [mul_smul_comm, smul_mul_assoc, hps, bareV_conj_plaqFamily Lx Ly N hLxE, starFamily_single]
  simp only [Equiv.neg_apply]
  congr 2; ring

private lemma bareV_conj_stabilizerPhaseOp (hLxE : Even Lx) (v p : Coord Lx Ly) :
    (bareV Lx Ly N hLxE).1 * stabilizerPhaseOp Lx Ly N v p * (bareV Lx Ly N hLxE).1ᴴ =
      stabilizerPhaseOp Lx Ly N p (pairSwap v) := by
  have hu : (bareV Lx Ly N hLxE).1ᴴ * (bareV Lx Ly N hLxE).1 = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (bareV Lx Ly N hLxE).2
  rw [stabilizerPhaseOp_def, stabilizerPhaseOp_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hmul (a b : ZMod N) :
      (bareV Lx Ly N hLxE).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N p b) *
        (bareV Lx Ly N hLxE).1ᴴ =
      starProj Lx Ly N p (-b) * plaqProj Lx Ly N (pairSwap v) (-a) := by
    calc (bareV Lx Ly N hLxE).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N p b) *
            (bareV Lx Ly N hLxE).1ᴴ
        = ((bareV Lx Ly N hLxE).1 * starProj Lx Ly N v a * (bareV Lx Ly N hLxE).1ᴴ) *
          ((bareV Lx Ly N hLxE).1 * plaqProj Lx Ly N p b * (bareV Lx Ly N hLxE).1ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (bareV Lx Ly N hLxE).1ᴴ (bareV Lx Ly N hLxE).1, hu,
            Matrix.one_mul]
      _ = plaqProj Lx Ly N (pairSwap v) (-a) * starProj Lx Ly N p (-b) := by
          rw [bareV_conj_starProj, bareV_conj_plaqProj]
      _ = starProj Lx Ly N p (-b) * plaqProj Lx Ly N (pairSwap v) (-a) :=
          (commute_starProj_plaqProj Lx Ly N p (pairSwap v) (-b) (-a)).eq.symm
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun b ↦ ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun a ↦ ?_
  simp only [Equiv.neg_apply]
  congr 2; ring

private lemma bareV_conj_cssPerm_pair (hLxE : Even Lx) (f g : Coord Lx Ly → Coord Lx Ly) :
    (bareV Lx Ly N hLxE).1 *
      cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
        Matrix.vecMulVec (plaqVec Lx Ly N (g v)) (starVec Lx Ly N (f v))) *
      (bareV Lx Ly N hLxE).1ᴴ =
    cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N (pairSwap (f v))) (starVec Lx Ly N (g v))) := by
  rw [← noncommProd_stabilizerPhaseOp_pair Lx Ly N (evenCols Lx Ly) f g,
    ← noncommProd_stabilizerPhaseOp_pair Lx Ly N (evenCols Lx Ly) g (fun v ↦ pairSwap (f v))]
  have hu : (bareV Lx Ly N hLxE).1ᴴ * (bareV Lx Ly N hLxE).1 = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (bareV Lx Ly N hLxE).2
  have hu' : (bareV Lx Ly N hLxE).1 * (bareV Lx Ly N hLxE).1ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (bareV Lx Ly N hLxE).2
  classical
  have hgen (S : Finset (Coord Lx Ly)) :
      (bareV Lx Ly N hLxE).1 *
        (S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
          fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) *
        (bareV Lx Ly N hLxE).1ᴴ =
      S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N (g v) (pairSwap (f v)))
        fun u _ w _ _ ↦
          commute_stabilizerPhaseOp Lx Ly N (g u) (pairSwap (f u)) (g w) (pairSwap (f w)) := by
    induction S using Finset.induction_on with
    | empty =>
      have h1 : (∅ : Finset (Coord Lx Ly)).noncommProd
          (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
          (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) = 1 :=
        Finset.noncommProd_empty _ _
      have h2 : (∅ : Finset (Coord Lx Ly)).noncommProd
          (fun v ↦ stabilizerPhaseOp Lx Ly N (g v) (pairSwap (f v)))
          (fun u _ w _ _ ↦
            commute_stabilizerPhaseOp Lx Ly N (g u) (pairSwap (f u)) (g w) (pairSwap (f w))) = 1 :=
        Finset.noncommProd_empty _ _
      rw [h1, h2, Matrix.mul_one, hu']
    | insert v S hv ih =>
      rw [Finset.noncommProd_insert_of_notMem S v _
          (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) hv,
        Finset.noncommProd_insert_of_notMem S v _
          (fun u _ w _ _ ↦
            commute_stabilizerPhaseOp Lx Ly N (g u) (pairSwap (f u)) (g w) (pairSwap (f w))) hv]
      calc (bareV Lx Ly N hLxE).1 * (stabilizerPhaseOp Lx Ly N (f v) (g v) *
              S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
                (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w))) *
              (bareV Lx Ly N hLxE).1ᴴ
          = ((bareV Lx Ly N hLxE).1 * stabilizerPhaseOp Lx Ly N (f v) (g v) *
              (bareV Lx Ly N hLxE).1ᴴ) *
            ((bareV Lx Ly N hLxE).1 *
              S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
                (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) *
              (bareV Lx Ly N hLxE).1ᴴ) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (bareV Lx Ly N hLxE).1ᴴ (bareV Lx Ly N hLxE).1, hu,
              Matrix.one_mul]
        _ = _ := by rw [bareV_conj_stabilizerPhaseOp, ih]
  exact hgen (evenCols Lx Ly)

/-- Exact fourth-power identity `(orderFourW)^4 ∝ I` (Appendix C, L2471). -/
theorem orderFourW_pow_four_proportional (hLxE : Even Lx) :
    IsProportionalToId ((orderFourW Lx Ly N hLxE).1 ^ 4) := by
  set V := (bareV Lx Ly N hLxE).1
  set D := (dressingD Lx Ly N).1
  have hV_unit : Vᴴ * V = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (bareV Lx Ly N hLxE).2
  have hD0 : D = cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N v) (starVec Lx Ly N v)) := by
    rw [show D = (dressingD Lx Ly N).1 from rfl, dressingD_coe, dressingDMat_def,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_sum]
    congr 2
    exact Finset.sum_congr rfl fun v _ ↦ vecMulVec_transpose_eq _ _
  have hD1 : V * D * Vᴴ = cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N (pairSwap v)) (starVec Lx Ly N v)) := by
    rw [hD0]; exact bareV_conj_cssPerm_pair Lx Ly N hLxE id id
  have hD2 : V * (V * D * Vᴴ) * Vᴴ = cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N (pairSwap v)) (starVec Lx Ly N (pairSwap v))) := by
    rw [hD1]; exact bareV_conj_cssPerm_pair Lx Ly N hLxE id pairSwap
  have hD3 : V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ = cssPermMat (1 - ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N v) (starVec Lx Ly N (pairSwap v))) := by
    rw [hD2]
    simpa [pairSwap_involutive hLxE] using bareV_conj_cssPerm_pair Lx Ly N hLxE pairSwap pairSwap
  have hD4_eq_D : V * (V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ) * Vᴴ = D := by
    rw [hD3, hD0]
    simpa [pairSwap_involutive hLxE] using bareV_conj_cssPerm_pair Lx Ly N hLxE pairSwap id
  have hprod4 : (V * D * Vᴴ) * (V * (V * D * Vᴴ) * Vᴴ) *
      (V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ) * D = cssPermMat (1 - (residualM Lx Ly N)ᵀ) := by
    have h00 (f₁ g₁ f₂ g₂ : Coord Lx Ly → Coord Lx Ly) :
        (∑ v ∈ evenCols Lx Ly,
          Matrix.vecMulVec (plaqVec Lx Ly N (f₁ v)) (starVec Lx Ly N (g₁ v))) *
        (∑ w ∈ evenCols Lx Ly,
          Matrix.vecMulVec (plaqVec Lx Ly N (f₂ w)) (starVec Lx Ly N (g₂ w))) = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun w _ ↦ by
        rw [vecMulVec_mul_vecMulVec, dotProduct_comm, plaqVec_dotProduct_starVec Lx Ly N, zero_smul]
    rw [hD3, hD2, hD1, hD0, cssPermMat_mul, cssPermMat_mul, cssPermMat_mul]
    congr 1
    set S0 := ∑ v ∈ evenCols Lx Ly, Matrix.vecMulVec (plaqVec Lx Ly N v) (starVec Lx Ly N v)
    set S1 := ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N (pairSwap v)) (starVec Lx Ly N v)
    set S2 := ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N (pairSwap v)) (starVec Lx Ly N (pairSwap v))
    set S3 := ∑ v ∈ evenCols Lx Ly,
      Matrix.vecMulVec (plaqVec Lx Ly N v) (starVec Lx Ly N (pairSwap v))
    have hS21 : S2 * S1 = 0 := h00 pairSwap pairSwap pairSwap id
    have hS32 : S3 * S2 = 0 := h00 id pairSwap pairSwap pairSwap
    have hS31 : S3 * S1 = 0 := h00 id pairSwap pairSwap id
    have hS03 : S0 * S3 = 0 := h00 id id id pairSwap
    have hS02 : S0 * S2 = 0 := h00 id id pairSwap pairSwap
    have hS01 : S0 * S1 = 0 := h00 id id pairSwap id
    have h21 : (1 - S2) * (1 - S1) = 1 - (S2 + S1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, hS21, sub_zero, sub_sub, add_comm]
    have h321 : (1 - S3) * (1 - (S2 + S1)) = 1 - (S3 + S2 + S1) := by
      rw [sub_mul, one_mul, mul_sub, mul_one, mul_add, hS32, hS31, add_zero, sub_zero]
      abel
    have hprod_eq : (1 - S0) * ((1 - S3) * ((1 - S2) * (1 - S1))) = 1 - (S0 + S1 + S2 + S3) := by
      rw [h21, h321, sub_mul, one_mul, mul_sub, mul_one, mul_add, mul_add,
        hS03, hS02, hS01, add_zero, add_zero, sub_zero]
      abel
    rw [hprod_eq]
    congr 1
    rw [residualM_def, Matrix.transpose_sum]
    simp only [S0, S1, S2, S3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hpv : pairSwap v = (v.1 + 1, v.2) := by simp [pairSwap_def, (mem_evenCols v).mp hv]
    rw [hpv, vecMulVec_transpose_eq]
    ext e₁ e₂
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, Pi.add_apply]
    ring
  have hW4_eq : (orderFourW Lx Ly N hLxE).1 ^ 4 =
      cssPermMat (1 - (residualM Lx Ly N)ᵀ) * (V ^ 4) := by
    rw [← hprod4, show (orderFourW Lx Ly N hLxE).1 = V * D from rfl,
      show (V * D) ^ 4 = V * D * V * D * V * D * V * D by simp only [pow_succ, pow_zero, one_mul,
        Matrix.mul_assoc],
      show V ^ 4 = V * V * V * V by simp only [pow_succ, pow_zero, one_mul, Matrix.mul_assoc]]
    have hV4_D : V * V * V * V * D = D * (V * V * V * V) := by
      have h := congrArg (· * (V * V * V * V)) hD4_eq_D
      calc V * V * V * V * D
          = (V * (V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ) * Vᴴ) * (V * V * V * V) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
              ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
              ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
              hV_unit, Matrix.mul_one]
        _ = D * (V * V * V * V) := h
    calc V * D * V * D * V * D * V * D
        = (V * D * Vᴴ) * (V * (V * D * Vᴴ) * Vᴴ) * (V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ) *
            (V * V * V * V * D) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul,
            ← Matrix.mul_assoc Vᴴ V, hV_unit, Matrix.one_mul]
      _ = (V * D * Vᴴ) * (V * (V * D * Vᴴ) * Vᴴ) * (V * (V * (V * D * Vᴴ) * Vᴴ) * Vᴴ) * D *
            (V * V * V * V) := by rw [hV4_D]; simp only [Matrix.mul_assoc]
  have h1M : (1 + (residualM Lx Ly N)ᵀ) * (1 - (residualM Lx Ly N)ᵀ) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, ← Matrix.transpose_mul,
      residualM_mul_self, Matrix.transpose_zero, sub_zero, sub_add_cancel]
  have hM1 : (1 - (residualM Lx Ly N)ᵀ) * (1 + (residualM Lx Ly N)ᵀ) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, ← Matrix.transpose_mul,
      residualM_mul_self, Matrix.transpose_zero, add_zero, add_sub_cancel_right]
  let Ku := cssPermUnitary (1 + (residualM Lx Ly N)ᵀ) (1 - (residualM Lx Ly N)ᵀ) h1M hM1
  have hcoe : (orderFourW Lx Ly N hLxE ^ 4).1 = (orderFourW Lx Ly N hLxE).1 ^ 4 := by simp
  rw [← hcoe, isProportionalToId_iff_conj_single]
  intro e
  rw [hcoe, hW4_eq, ← cssPermUnitary_coe _ _ h1M hM1, conjTranspose_mul]
  constructor
  · have hassoc : (Ku.1 * V ^ 4) * pauliZX (Pi.single e 1) 0 * ((V ^ 4)ᴴ * Ku.1ᴴ) =
        Ku.1 * (V ^ 4 * quditZ (Pi.single e 1) * (V ^ 4)ᴴ) * Ku.1ᴴ := by
      simp only [pauliZX_zero_right, Matrix.mul_assoc]
    rw [hassoc, bareV_pow_four_conj_quditZ Lx Ly N hLxE, cssPermUnitary_conj_quditZ,
      Matrix.mulVec_mulVec, h1M, Matrix.one_mulVec, pauliZX_zero_right]
  · have hassoc : (Ku.1 * V ^ 4) * pauliZX 0 (Pi.single e 1) * ((V ^ 4)ᴴ * Ku.1ᴴ) =
        Ku.1 * (V ^ 4 * quditX (Pi.single e 1) * (V ^ 4)ᴴ) * Ku.1ᴴ := by
      simp only [pauliZX_zero_left, Matrix.mul_assoc]
    rw [hassoc, bareV_pow_four_conj_quditX Lx Ly N hLxE, cssPermUnitary_conj_quditX,
      Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose, Matrix.mulVec_mulVec]
    have hinv : (1 - residualM Lx Ly N) * (1 + residualM Lx Ly N) = 1 := by
      rw [sub_mul, one_mul, mul_add, mul_one, residualM_mul_self, add_zero, add_sub_cancel_right]
    rw [hinv, Matrix.one_mulVec, pauliZX_zero_left]

/-- **Appendix C Main Theorem** (L2229–2473): on any torus with `Even Lx`, `Lx ≥ 2`, `Ly ≥ 2`,
and `N ≥ 2`, `orderFourW := R U_{em} D` is a locality-preserving Clifford realization of the
$\mathbb{Z}_N$ $e$-$m$ exchange (Definition 2) of exact projective order `4`:
`W^4 ∝ I` and `W^k ≁ I` for `0 < k < 4`. -/
theorem appendix_C_order_four_clifford_realization (hLxE : Even Lx)
    (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) (hN : 2 ≤ N) :
    IsZNEMSymmetry 12 (orderFourW Lx Ly N hLxE) ∧
      IsProportionalToId ((orderFourW Lx Ly N hLxE).1 ^ 4) ∧
      ∀ k : ℕ, 0 < k → k < 4 → ¬ IsProportionalToId ((orderFourW Lx Ly N hLxE).1 ^ k) := by
  refine ⟨orderFourW_isZNEMSymmetry Lx Ly N hLxE,
    orderFourW_pow_four_proportional Lx Ly N hLxE, fun k hk0 hk4 hprop ↦ ?_⟩
  have h1ne0 : (1 : ZMod N) ≠ 0 := by have : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
  have h1x : (1 : ZMod Lx) ≠ 0 := by have : Fact (1 < Lx) := ⟨by omega⟩; exact one_ne_zero
  have h1y : (1 : ZMod Ly) ≠ 0 := by have : Fact (1 < Ly) := ⟨by omega⟩; exact one_ne_zero
  have hfix (A : Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ) :
      ((orderFourW Lx Ly N hLxE).1 ^ k) * A * ((orderFourW Lx Ly N hLxE).1 ^ k)ᴴ = A := by
    obtain ⟨c, hc⟩ := (isProportionalToId_def _).mp hprop
    have hcoe : (orderFourW Lx Ly N hLxE ^ k).1 = (orderFourW Lx Ly N hLxE).1 ^ k := by simp
    have hU : (orderFourW Lx Ly N hLxE).1 ^ k * ((orderFourW Lx Ly N hLxE).1 ^ k)ᴴ = 1 := by
      rw [← hcoe, ← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.mp (orderFourW Lx Ly N hLxE ^ k).2
    rw [hc] at hU ⊢
    have hcc : star c * c = 1 := by
      have h1 : (star c * c) • (1 : Matrix (Edge Lx Ly → ZMod N)
          (Edge Lx Ly → ZMod N) ℂ) = 1 := by
        simpa [conjTranspose_smul, smul_smul, mul_comm] using hU
      have := congrFun (congrFun h1 0) 0; simpa using this
    calc (c • (1 : Matrix _ _ ℂ)) * A * (c • (1 : Matrix _ _ ℂ))ᴴ
        = (star c * c) • A := by simp [conjTranspose_smul, smul_smul]
      _ = A := by rw [hcc, one_smul]
  have hW2_A (a : Coord Lx Ly → ZMod N) :
      ((orderFourW Lx Ly N hLxE).1 ^ 2) * starFamily Lx Ly N a *
        ((orderFourW Lx Ly N hLxE).1 ^ 2)ᴴ = starFamily Lx Ly N (pairSwapMat Lx Ly N *ᵥ a) := by
    rw [sq, conjTranspose_mul]
    have hassoc :
        ((orderFourW Lx Ly N hLxE).1 * (orderFourW Lx Ly N hLxE).1) * starFamily Lx Ly N a *
          ((orderFourW Lx Ly N hLxE).1ᴴ * (orderFourW Lx Ly N hLxE).1ᴴ) =
        (orderFourW Lx Ly N hLxE).1 *
          ((orderFourW Lx Ly N hLxE).1 * starFamily Lx Ly N a * (orderFourW Lx Ly N hLxE).1ᴴ) *
          (orderFourW Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    rw [hassoc, orderFourW_conj_starFamily, orderFourW_conj_plaqFamily]
  have hW3_A (a : Coord Lx Ly → ZMod N) :
      ((orderFourW Lx Ly N hLxE).1 ^ 3) * starFamily Lx Ly N a *
        ((orderFourW Lx Ly N hLxE).1 ^ 3)ᴴ = plaqFamily Lx Ly N a := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, pow_add, pow_one, conjTranspose_mul]
    have hassoc :
        ((orderFourW Lx Ly N hLxE).1 * (orderFourW Lx Ly N hLxE).1 ^ 2) * starFamily Lx Ly N a *
          (((orderFourW Lx Ly N hLxE).1 ^ 2)ᴴ * (orderFourW Lx Ly N hLxE).1ᴴ) =
        (orderFourW Lx Ly N hLxE).1 *
          ((orderFourW Lx Ly N hLxE).1 ^ 2 * starFamily Lx Ly N a *
            ((orderFourW Lx Ly N hLxE).1 ^ 2)ᴴ) *
          (orderFourW Lx Ly N hLxE).1ᴴ := by simp only [Matrix.mul_assoc]
    rw [hassoc, hW2_A, orderFourW_conj_starFamily]
    have hP2 : pairSwapMat Lx Ly N *ᵥ (pairSwapMat Lx Ly N *ᵥ a) = a := by
      ext p; simp [pairSwapMat_mulVec Lx Ly N hLxE, pairSwap_involutive hLxE]
    rw [hP2]
  interval_cases k
  · have hA := hfix (starFamily Lx Ly N (Pi.single (0, 0) 1))
    rw [pow_one, orderFourW_conj_starFamily, plaqFamily_def, starFamily_def] at hA
    have hinj := pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (hA.trans (one_smul ℂ _).symm)) one_ne_zero
    have hc := congrFun hinj.2.2 (hEdge (0, 0))
    simp [G1_mulVec_hEdge, h1x, h1ne0.symm] at hc
  · have hA := hfix (starFamily Lx Ly N (Pi.single (0, 0) 1))
    rw [hW2_A, starFamily_def, starFamily_def] at hA
    have hinj := pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (hA.trans (one_smul ℂ _).symm)) one_ne_zero
    have hc := congrFun hinj.2.2 (vEdge (0, 0))
    rw [G1_mulVec_vEdge, G1_mulVec_vEdge, pairSwapMat_mulVec Lx Ly N hLxE,
      pairSwapMat_mulVec Lx Ly N hLxE] at hc
    have hps0 : pairSwap (0, (0 : ZMod Ly)) = ((1 : ZMod Lx), 0) := by
      simp [pairSwap_def]
    have hps01 : pairSwap (0, (0 : ZMod Ly) + 1) = ((1 : ZMod Lx), 1) := by
      simp [pairSwap_def]
    rw [hps0, hps01] at hc
    simp [h1x, h1y, h1ne0.symm] at hc
  · have hA := hfix (starFamily Lx Ly N (Pi.single (0, 0) 1))
    rw [hW3_A, plaqFamily_def, starFamily_def] at hA
    have hinj := pauliZX_injective_up_to_phase _ _ _ _
      ((one_smul ℂ _).trans (hA.trans (one_smul ℂ _).symm)) one_ne_zero
    have hc := congrFun hinj.2.2 (hEdge (0, 0))
    simp [G1_mulVec_hEdge, h1x, h1ne0.symm] at hc

end Unitaries

end OrderFourClifford

/-! ## Unconditional Non-Vacuity Witnesses for Main Theorems 1, 2, and 3 -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 1 (`IsZ2EMSymmetry`) on a
`99 × 99` torus with `R = 6`. -/
theorem witness_theorem_1_hypotheses :
    ∃ (U : Matrix.unitaryGroup (Edge 99 99 → ZMod 2) ℂ),
      10 * 6 + 38 < 99 ∧ 10 * 6 + 38 < 99 ∧ IsZ2EMSymmetry 6 U :=
  ⟨explicitUem 99 99 2, by omega, by omega, explicitUem_isZ2EMSymmetry 99 99⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2 (`IsDiagonalZ2EMExchange`)
on a `24 × 24` torus with `R = 6`. -/
theorem witness_theorem_2_hypotheses :
    ∃ (U : Matrix.unitaryGroup (Edge 24 24 → ZMod 2) ℂ),
      2 * 6 + 10 < 24 ∧ 2 * 6 + 10 < 24 ∧ IsDiagonalZ2EMExchange 6 U :=
  ⟨explicitUem 24 24 2, by omega, by omega, explicitUem_isDiagonalZ2EMExchange 24 24⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 3 (`IsZNEMSymmetry` with even
`N = 4`) realized by the order-4 Clifford exchange `orderFourW` on a `140 × 140` torus
(`R = 12`). -/
theorem witness_theorem_3_hypotheses :
    ∃ (U : Matrix.unitaryGroup (Edge 140 140 → ZMod 4) ℂ),
      Even 4 ∧ 10 * 12 + 18 < 140 ∧ 10 * 12 + 18 < 140 ∧ IsZNEMSymmetry 12 U :=
  ⟨orderFourW 140 140 4 ⟨70, rfl⟩, ⟨2, rfl⟩, by omega, by omega,
    orderFourW_isZNEMSymmetry 140 140 4 ⟨70, rfl⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2610_02097
