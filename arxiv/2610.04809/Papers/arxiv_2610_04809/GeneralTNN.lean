module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Pan, Mark Skandera, Jiayuan Wang,
   "From Unit Interval Orders to Totally Nonnegative Matrices: Permanental Inequalities and
   Bruhat-Increasing Bijections", arXiv:2610.04809, https://arxiv.org/abs/2610.04809. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TotalPositivity.BruhatPairing
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2610_04809.BalancedBruhat

/-!
# Unbalanced Prefix Embeddings and General Permanental Inequalities for TNN Matrices

This module formalizes the generalized Young subgroups $\mathfrak{A}_{n, h}$, fixed-prefix
permutation subsets $\mathfrak{S}_k^{[r]}$, the fixed-prefix stability property of $F_k$, the
shift embedding $\iota_\ell : \mathfrak{S}_{2k-\ell} \to \mathfrak{S}_{2k}$ preserving a prefix,
the Bruhat-decreasing injection $g_{n, h} : \mathfrak{B}_n \to \mathfrak{A}_{n, h}$ for all
$h \in [1, n - 1]$, and the general totally nonnegative permanental inequality from Section 9 of
S. Pan, M. Skandera, and J. Wang, *From Unit Interval Orders to Totally Nonnegative Matrices:
Permanental Inequalities and Bruhat-Increasing Bijections* (`arXiv:2610.04809`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_04809.setAnh`, `Papers.arxiv_2610_04809.permanent_prefix_mul_compl`,
  `Papers.arxiv_2610_04809.fixedPrefixPerm`,
  `Papers.arxiv_2610_04809.fixedPrefixPerm_of_paramF`.
* `Papers.arxiv_2610_04809.shiftPrefixPerm`, `Papers.arxiv_2610_04809.iotaEmbed`,
  `Papers.arxiv_2610_04809.shiftPrefixEquiv`,
  `Papers.arxiv_2610_04809.shiftPrefixPerm_bruhatLE_iff`,
  `Papers.arxiv_2610_04809.image_shiftPrefixPerm_setAnh`,
  `Papers.arxiv_2610_04809.image_shiftPrefixPerm_setBn`,
  `Papers.arxiv_2610_04809.fInvMap_shiftPrefixPerm_mem_image_setAnh`.
* `Papers.arxiv_2610_04809.mapRU_mem_setAnh`, `Papers.arxiv_2610_04809.mapRUSetAnhEquiv`,
  `Papers.arxiv_2610_04809.gMap`, `Papers.arxiv_2610_04809.gMap_mem_setAnh`,
  `Papers.arxiv_2610_04809.gMap_injOn`, `Papers.arxiv_2610_04809.gMap_bruhatLE`,
  `Papers.arxiv_2610_04809.gEmbedding`.
* `Papers.arxiv_2610_04809.permanent_even_odd_le_prefix_of_mem`,
  `Papers.arxiv_2610_04809.permanent_even_odd_le_prefix`,
  `Papers.arxiv_2610_04809.example_unbalanced_permanent_five_one`.
-/

public section

namespace Papers.arxiv_2610_04809

/-! ### Section 1: Generalized Young Subgroup `setAnh` and `fixedPrefixPerm` -/

/-- The generalized Young subgroup $\mathfrak{A}_{n, h}$ of permutations stabilizing the initial
$h$-element prefix. -/
def setAnh (n h : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, i.val < h → (w i).val < h

theorem setAnh_def (n h : ℕ) : setAnh n h =
    Finset.univ.filter fun w : Equiv.Perm (Fin n) ↦ ∀ i : Fin n, i.val < h → (w i).val < h := by
  rfl

@[simp, grind =] theorem mem_setAnh {n h : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setAnh n h ↔ ∀ i : Fin n, i.val < h → (w i).val < h := by simp [setAnh]

/-- Membership in $\mathfrak{A}_{n, h}$ is equivalent to preserving and reflecting `< h`. -/
theorem mem_setAnh_iff_lt_iff {n h : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setAnh n h ↔ ∀ i : Fin n, (w i).val < h ↔ i.val < h := by
  refine ⟨fun hw i ↦ ⟨fun hwi ↦ ?_, mem_setAnh.mp hw i⟩,
    fun h ↦ mem_setAnh.mpr fun i hi ↦ (h i).mpr hi⟩
  have hsub : (prefixFinset n h).image w ⊆ prefixFinset n h := fun y hy ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact mem_prefixFinset.mpr (mem_setAnh.mp hw j (mem_prefixFinset.mp hj))
  have heq : (prefixFinset n h).image w = prefixFinset n h :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injective _ w.injective])
  obtain ⟨j, hj, hjw⟩ := Finset.mem_image.mp (heq.symm ▸ mem_prefixFinset.mpr hwi)
  exact w.injective hjw ▸ mem_prefixFinset.mp hj

/-- Two-block characterization of $\mathfrak{A}_{n, h}$. -/
theorem mem_setAnh_iff_blocks {n h : ℕ} {w : Equiv.Perm (Fin n)} :
    w ∈ setAnh n h ↔
      (∀ i : Fin n, i.val < h → (w i).val < h) ∧ (∀ i : Fin n, h ≤ i.val → h ≤ (w i).val) := by
  rw [mem_setAnh_iff_lt_iff]
  refine ⟨fun hw ↦ ⟨fun i hi ↦ (hw i).mpr hi, fun i hi ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ i ↦ ⟨fun hwi ↦ not_le.mp fun hi ↦ not_lt.mpr (h₂ i hi) hwi, h₁ i⟩⟩
  exact not_lt.mp (mt (hw i).mp (not_lt.mpr hi))

theorem one_mem_setAnh (n h : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ setAnh n h :=
  mem_setAnh.mpr fun _ hi ↦ hi

@[simp] theorem setAnh_half (n : ℕ) : setAnh n (n / 2) = setAn n := by rw [setAnh_def, setAn_def]

@[simp] theorem setAnh_ceil_half (n : ℕ) : setAnh n ((n + 1) / 2) = setTildeAn n := by
  rw [setAnh_def, setTildeAn_def]

theorem setAnh_zero (n : ℕ) : setAnh n 0 = Finset.univ := by ext w; simp

theorem setAnh_of_le {n h : ℕ} (hh : n ≤ h) : setAnh n h = Finset.univ := by
  ext w; simp only [mem_setAnh, Finset.mem_univ, iff_true]
  exact fun _ _ ↦ lt_of_lt_of_le (w _).isLt hh

/-- Complementary prefix permanent product expansion indexed by $\mathfrak{A}_{n, h}$:
$\mathrm{perm}(A_{[1, h], [1, h]}) \cdot \mathrm{perm}(A_{[h + 1, n], [h + 1, n]}) =
\sum_{w \in \mathfrak{A}_{n, h}} \prod_i A_{i, w(i)}$. -/
theorem permanent_prefix_mul_compl {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (h : ℕ) :
    (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent =
    ∑ w ∈ setAnh n h, ∏ i : Fin n, A i (w i) := by
  rw [permanent_submatrix_mul_compl]; congr 1; ext w; simp

/-- The fixed-prefix subset $\mathfrak{S}_k^{[r]} = \{w \in \mathfrak{S}_k \mid \forall i < r,\,
w(i) = i\}$ of permutations fixing the first $r$ elements of `Fin k`. -/
def fixedPrefixPerm (k r : ℕ) : Finset (Equiv.Perm (Fin k)) :=
  Finset.univ.filter fun w : Equiv.Perm (Fin k) ↦ ∀ i : Fin k, i.val < r → w i = i

theorem fixedPrefixPerm_def (k r : ℕ) : fixedPrefixPerm k r =
    Finset.univ.filter fun w : Equiv.Perm (Fin k) ↦ ∀ i : Fin k, i.val < r → w i = i := by rfl

@[simp, grind =] theorem mem_fixedPrefixPerm {k r : ℕ} {w : Equiv.Perm (Fin k)} :
    w ∈ fixedPrefixPerm k r ↔ ∀ i : Fin k, i.val < r → w i = i := by simp [fixedPrefixPerm]

@[simp] theorem fixedPrefixPerm_zero (k : ℕ) : fixedPrefixPerm k 0 = Finset.univ := by ext w; simp

@[simp] theorem fixedPrefixPerm_self (k : ℕ) : fixedPrefixPerm k k = {1} := by
  ext w; simp only [mem_fixedPrefixPerm, Finset.mem_singleton]
  exact ⟨fun hw ↦ Equiv.ext fun i ↦ hw i i.isLt, fun h i _ ↦ by rw [h]; rfl⟩

theorem symm_mem_fixedPrefixPerm {k r : ℕ} {w : Equiv.Perm (Fin k)}
    (hw : w ∈ fixedPrefixPerm k r) : w.symm ∈ fixedPrefixPerm k r :=
  mem_fixedPrefixPerm.mpr fun i hi ↦ w.injective (by simp [mem_fixedPrefixPerm.mp hw i hi])

private theorem le_val_apply_of_mem_fixedPrefixPerm {k r : ℕ} {w : Equiv.Perm (Fin k)}
    (hw : w ∈ fixedPrefixPerm k r) {j : Fin k} (hj : r ≤ j.val) : r ≤ (w j).val := by
  by_contra hlt
  have := w.injective (mem_fixedPrefixPerm.mp hw (w j) (Nat.lt_of_not_ge hlt)); omega

/-! ### Section 2: Fixed-Prefix Stability of `paramF` -/

/-- **Fixed-prefix property of $F_k$**: for $m < k$ and $F_k(\sigma, \tau) = (\alpha, \beta)$, if
$\alpha \in \mathfrak{S}_k^{[\lceil m / 2 \rceil]}$ and $\beta \in
\mathfrak{S}_k^{[\lfloor m / 2 \rfloor]}$, then $\sigma \in \mathfrak{S}_k^{[m]}$. -/
theorem fixedPrefixPerm_of_paramF {k m : ℕ} (hm : m < k)
    {σ τ α β : Equiv.Perm (Fin k)} (hF : paramF k σ τ = (α, β))
    (hα : α ∈ fixedPrefixPerm k ((m + 1) / 2)) (hβ : β ∈ fixedPrefixPerm k (m / 2)) :
    σ ∈ fixedPrefixPerm k m := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    rcases m with _ | m'
    · simp
    · obtain ⟨d, σ', rfl⟩ := exists_insMin σ
      let h₀ : Fin (k + 1) := τ.symm (Fin.last k); let τ' : Equiv.Perm (Fin k) := removeMax τ
      have hτ_eq : insMax h₀ τ' = τ := by rw [insMax_def]; exact ins_removeMax τ
      let α' := (paramF k σ' τ').1; let β' := (paramF k σ' τ').2
      have hstep := paramF_insMin_insMax σ' τ' d h₀
      rw [hτ_eq, hF] at hstep; obtain ⟨hα_eq, hβ_eq⟩ := Prod.mk.inj hstep
      have hd : d = 0 := α.injective ((by rw [hα_eq, insMin_apply_same] : α d = 0).trans
        (mem_fixedPrefixPerm.mp hα 0 (by dsimp only [Fin.val_zero]; omega)).symm)
      subst hd
      have hβ' : β' ∈ fixedPrefixPerm k (m' / 2) := mem_fixedPrefixPerm.mpr fun j hj ↦ by
        have hαj := mem_fixedPrefixPerm.mp hα j.succ (by rw [Fin.val_succ]; omega)
        have hins : α j.succ = (β' j).succ := by
          rw [hα_eq, ← congrFun Fin.succAbove_zero j, insMin_apply_succAbove]
        exact Fin.succ_injective k (hins.symm.trans hαj)
      have hh₀ : (m' + 1) / 2 ≤ h₀.val := by
        by_contra hlt
        have hfix := mem_fixedPrefixPerm.mp hβ h₀ (Nat.lt_of_not_ge hlt)
        have : h₀.val = k := congrArg Fin.val (hfix.symm.trans (by rw [hβ_eq, insMax_apply_same]))
        omega
      have hα' : α' ∈ fixedPrefixPerm k ((m' + 1) / 2) := mem_fixedPrefixPerm.mpr fun j hj ↦ by
        have hβj := mem_fixedPrefixPerm.mp hβ j.castSucc (by rw [Fin.val_castSucc]; exact hj)
        have hins : β j.castSucc = (α' j).castSucc := by
          rw [hβ_eq, insMax_apply_of_lt h₀ α' (Fin.lt_def.mpr (by rw [Fin.val_castSucc]; omega))]
          rfl
        exact Fin.castSucc_injective k (hins.symm.trans hβj)
      have hσ' := ih (by omega) (Prod.eta (paramF k σ' τ')).symm hα' hβ'
      refine mem_fixedPrefixPerm.mpr fun i ↦ (0 : Fin (k + 1)).succAboveCases ?_ (fun j hj ↦ ?_) i
      · exact fun _ ↦ insMin_apply_same 0 σ'
      · rw [insMin_apply_succAbove, Fin.succAbove_zero]
        rw [Fin.succAbove_zero, Fin.val_succ] at hj
        exact congrArg Fin.succ (mem_fixedPrefixPerm.mp hσ' j (by omega))

/-! ### Section 3: Prefix-Shift Embedding `shiftPrefixPerm` and Embedded Image Characterization -/

private theorem shiftPrefixPerm_inv_aux {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w₁ w₂ : Equiv.Perm (Fin n)) (hw : ∀ j, w₂ (w₁ j) = j) (x : Fin N) :
    (let y : Fin N := if hx : x.val < ℓ then x else ⟨ℓ + (w₁ ⟨x.val - ℓ, by omega⟩).val, by omega⟩
    if hy : y.val < ℓ then y else ⟨ℓ + (w₂ ⟨y.val - ℓ, by omega⟩).val, by omega⟩) = x := by
  by_cases hx : x.val < ℓ
  · dsimp only; simp [hx]
  · apply Fin.ext; have hy : ¬ ℓ + (w₁ ⟨x.val - ℓ, by omega⟩).val < ℓ := by omega
    dsimp only; simp only [hx, ↓reduceDIte, hy]
    have hidx : (⟨ℓ + (w₁ ⟨x.val - ℓ, by omega⟩).val - ℓ, by omega⟩ : Fin n) =
        w₁ ⟨x.val - ℓ, by omega⟩ := by ext; dsimp only; omega
    rw [hidx, hw]; dsimp only; omega

/-- Prefix-shift embedding $\iota_\ell : \mathfrak{S}_n \to \mathfrak{S}_N$ (where $\ell + n = N$)
adjoining the fixed initial prefix $\{0, \dots, \ell - 1\}$ and shifting $w$ by $\ell$. -/
def shiftPrefixPerm {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin N) where
  toFun i := if hi : i.val < ℓ then i else ⟨ℓ + (w ⟨i.val - ℓ, by omega⟩).val, by omega⟩
  invFun j := if hj : j.val < ℓ then j else ⟨ℓ + (w.symm ⟨j.val - ℓ, by omega⟩).val, by omega⟩
  left_inv := shiftPrefixPerm_inv_aux ℓ hN w w.symm w.symm_apply_apply
  right_inv := shiftPrefixPerm_inv_aux ℓ hN w.symm w w.apply_symm_apply

theorem shiftPrefixPerm_def {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) (w : Equiv.Perm (Fin n)) :
    (shiftPrefixPerm ℓ hN w : Fin N → Fin N) = fun i ↦
      if hi : i.val < ℓ then i else ⟨ℓ + (w ⟨i.val - ℓ, by omega⟩).val, by omega⟩ := by rfl

/-- Canonical specialization $\iota_\ell : \mathfrak{S}_n \to \mathfrak{S}_{\ell + n}$. -/
abbrev iotaEmbed (ℓ : ℕ) {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (ℓ + n)) :=
  shiftPrefixPerm ℓ rfl w

@[simp, grind =] theorem shiftPrefixPerm_apply_lt {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w : Equiv.Perm (Fin n)) {i : Fin N} (hi : i.val < ℓ) : shiftPrefixPerm ℓ hN w i = i := by
  change (if h : i.val < ℓ then _ else _) = _; simp [hi]

@[simp, grind =] theorem shiftPrefixPerm_apply_ge {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w : Equiv.Perm (Fin n)) {i : Fin N} (hi : ℓ ≤ i.val) :
    shiftPrefixPerm ℓ hN w i = ⟨ℓ + (w ⟨i.val - ℓ, by omega⟩).val, by omega⟩ := by
  change (if h : i.val < ℓ then _ else _) = _; simp [not_lt.mpr hi]

@[simp] theorem shiftPrefixPerm_symm {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) (w : Equiv.Perm (Fin n)) :
    (shiftPrefixPerm ℓ hN w).symm = shiftPrefixPerm ℓ hN w.symm := by rfl

@[simp] theorem shiftPrefixPerm_one {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) :
    shiftPrefixPerm ℓ hN (1 : Equiv.Perm (Fin n)) = 1 := by
  ext i; by_cases hi : i.val < ℓ
  · rw [shiftPrefixPerm_apply_lt ℓ hN 1 hi]; rfl
  · rw [shiftPrefixPerm_apply_ge ℓ hN 1 (not_lt.mp hi)]; dsimp only [Equiv.Perm.coe_one, id_eq]
    omega

theorem shiftPrefixPerm_mem_fixedPrefixPerm {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w : Equiv.Perm (Fin n)) : shiftPrefixPerm ℓ hN w ∈ fixedPrefixPerm N ℓ :=
  mem_fixedPrefixPerm.mpr fun _ hi ↦ shiftPrefixPerm_apply_lt ℓ hN w hi

theorem shiftPrefixPerm_injective {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) :
    Function.Injective (shiftPrefixPerm ℓ hN) := fun w₁ w₂ h ↦ Equiv.ext fun j ↦ Fin.ext <| by
  have hj := congrArg (fun v : Equiv.Perm (Fin N) ↦ (v ⟨ℓ + j.val, by omega⟩).val) h
  rw [shiftPrefixPerm_apply_ge ℓ hN w₁ (by dsimp only; omega),
    shiftPrefixPerm_apply_ge ℓ hN w₂ (by dsimp only; omega)] at hj
  dsimp only at hj
  have hidx : (⟨ℓ + j.val - ℓ, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
  rw [hidx] at hj; omega

@[simp] theorem shiftPrefixPerm_eq_iff {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    {v w : Equiv.Perm (Fin n)} : shiftPrefixPerm ℓ hN v = shiftPrefixPerm ℓ hN w ↔ v = w :=
  ⟨fun h ↦ shiftPrefixPerm_injective ℓ hN h, fun h ↦ h ▸ rfl⟩

private theorem shiftPrefixInv_aux {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    {v₁ v₂ : Equiv.Perm (Fin N)} (hv₁ : v₁ ∈ fixedPrefixPerm N ℓ) (hinv : ∀ x, v₂ (v₁ x) = x)
    (i : Fin n) :
    (⟨(v₂ ⟨ℓ + ((v₁ ⟨ℓ + i.val, by omega⟩).val - ℓ),
        by have := i.isLt; have := (v₁ ⟨ℓ + i.val, by omega⟩).isLt; omega⟩).val - ℓ,
      by have := i.isLt; have := (v₂ ⟨ℓ + ((v₁ ⟨ℓ + i.val, by omega⟩).val - ℓ), by omega⟩).isLt
         omega⟩ : Fin n) = i := by
  apply Fin.ext; dsimp only
  have hge := le_val_apply_of_mem_fixedPrefixPerm hv₁ (j := ⟨ℓ + i.val, by omega⟩)
    (by dsimp only; omega)
  have hmk : (⟨ℓ + ((v₁ ⟨ℓ + i.val, by omega⟩).val - ℓ), by omega⟩ : Fin N) =
      v₁ ⟨ℓ + i.val, by omega⟩ := by ext; dsimp only; omega
  rw [hmk, hinv]; dsimp only; omega

private def shiftPrefixInv {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (v : {v : Equiv.Perm (Fin N) // v ∈ fixedPrefixPerm N ℓ}) : Equiv.Perm (Fin n) where
  toFun i := ⟨(v.1 ⟨ℓ + i.val, by omega⟩).val - ℓ,
    by have := i.isLt; have := (v.1 ⟨ℓ + i.val, by omega⟩).isLt; omega⟩
  invFun j := ⟨(v.1.symm ⟨ℓ + j.val, by omega⟩).val - ℓ,
    by have := j.isLt; have := (v.1.symm ⟨ℓ + j.val, by omega⟩).isLt; omega⟩
  left_inv := shiftPrefixInv_aux ℓ hN v.2 v.1.symm_apply_apply
  right_inv := shiftPrefixInv_aux ℓ hN (symm_mem_fixedPrefixPerm v.2) v.1.apply_symm_apply

/-- Equivalence $\mathfrak{S}_n \simeq \mathfrak{S}_N^{[\ell]}$ induced by $\iota_\ell$ when
$\ell + n = N$. -/
def shiftPrefixEquiv {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N) :
    Equiv.Perm (Fin n) ≃ {v : Equiv.Perm (Fin N) // v ∈ fixedPrefixPerm N ℓ} where
  toFun w := ⟨shiftPrefixPerm ℓ hN w, shiftPrefixPerm_mem_fixedPrefixPerm ℓ hN w⟩
  invFun v := shiftPrefixInv ℓ hN v
  left_inv w := Equiv.ext fun i ↦ Fin.ext <| by
    change (shiftPrefixPerm ℓ hN w ⟨ℓ + i.val, _⟩).val - ℓ = (w i).val
    rw [shiftPrefixPerm_apply_ge ℓ hN w (by dsimp only; omega)]; dsimp only
    have hidx : (⟨ℓ + i.val - ℓ, by omega⟩ : Fin n) = i := by ext; dsimp only; omega
    rw [hidx]; omega
  right_inv v := Subtype.ext <| Equiv.ext fun i ↦ Fin.ext <| by
    by_cases hi : i.val < ℓ
    · rw [shiftPrefixPerm_apply_lt ℓ hN _ hi, mem_fixedPrefixPerm.mp v.2 i hi]
    · rw [shiftPrefixPerm_apply_ge ℓ hN _ (not_lt.mp hi)]
      change ℓ + ((v.1 ⟨ℓ + (i.val - ℓ), _⟩).val - ℓ) = (v.1 i).val
      have := le_val_apply_of_mem_fixedPrefixPerm v.2 (j := i) (not_lt.mp hi)
      have hidx : (⟨ℓ + (i.val - ℓ), by omega⟩ : Fin N) = i := by ext; dsimp only; omega
      rw [hidx]; omega

@[simp] theorem shiftPrefixEquiv_apply_coe {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w : Equiv.Perm (Fin n)) : (shiftPrefixEquiv ℓ hN w).1 = shiftPrefixPerm ℓ hN w := by rfl

/-- Worked $n = 6, h = 2$ ($\ell = 2$) example verifying $\iota_2(143256) = 12365478$ and
$\iota_2^{-1}(12365478) = 143256$ in $0$-based `Equiv.Perm`. -/
theorem example_iotaEmbed_two :
    let w : Equiv.Perm (Fin 6) := Equiv.swap 1 3; let v : Equiv.Perm (Fin 8) := Equiv.swap 3 5
    ∃ hv : v ∈ fixedPrefixPerm 8 2,
      iotaEmbed 2 w = v ∧ (shiftPrefixEquiv 2 rfl).symm ⟨v, hv⟩ = w := by
  dsimp only
  have hv : (Equiv.swap 3 5 : Equiv.Perm (Fin 8)) ∈ fixedPrefixPerm 8 2 :=
    mem_fixedPrefixPerm.mpr (by decide)
  have heq : iotaEmbed 2 (Equiv.swap 1 3 : Equiv.Perm (Fin 6)) = Equiv.swap 3 5 := by decide
  refine ⟨hv, heq, (shiftPrefixEquiv 2 rfl).injective (Subtype.ext ?_)⟩
  rw [(shiftPrefixEquiv 2 rfl).apply_symm_apply, shiftPrefixEquiv_apply_coe]; exact heq.symm

/-- Exact rank-function shift identity for $\iota_\ell$:
$r_{\iota_\ell(w)}(a, b) = \min(\ell, a, b) + r_w(a - \ell, b - \ell)$. -/
theorem rankFn_shiftPrefixPerm {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    (w : Equiv.Perm (Fin n)) (a b : ℕ) :
    rankFn (shiftPrefixPerm ℓ hN w) a b = min ℓ (min a b) + rankFn w (a - ℓ) (b - ℓ) := by
  rw [rankFn_def, rankFn_def, ← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun i : Fin N ↦ i.val < a ∧ (shiftPrefixPerm ℓ hN w i).val < b)
    (p := fun i : Fin N ↦ i.val < ℓ)]
  congr 1
  · rw [Finset.filter_filter]
    have heq : (Finset.univ.filter fun i : Fin N ↦
          (i.val < a ∧ (shiftPrefixPerm ℓ hN w i).val < b) ∧ i.val < ℓ) =
        Finset.univ.filter fun i : Fin N ↦ i.val < min ℓ (min a b) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_min_iff]
      exact ⟨fun ⟨⟨ha, hb⟩, hℓ⟩ ↦ ⟨hℓ, ha, shiftPrefixPerm_apply_lt ℓ hN w hℓ ▸ hb⟩,
        fun ⟨hℓ, ha, hb⟩ ↦ ⟨⟨ha, by rwa [shiftPrefixPerm_apply_lt ℓ hN w hℓ]⟩, hℓ⟩⟩
    rw [heq, Fin.card_filter_val_lt, Nat.min_eq_right (by omega)]
  · rw [Finset.filter_filter]
    refine Finset.card_bij (fun i hi ↦ (⟨i.val - ℓ, by
        have := i.isLt; have := (Finset.mem_filter.mp hi).2.2; omega⟩ : Fin n))
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
      (fun j hj ↦ ⟨⟨ℓ + j.val, by omega⟩, ?_, by ext; dsimp only; omega⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi ⊢
      rw [shiftPrefixPerm_apply_ge ℓ hN w hi.2] at hi; dsimp only at hi; omega
    · have h₁ : ℓ ≤ i₁.val := not_lt.mp (Finset.mem_filter.mp hi₁).2.2
      have h₂ : ℓ ≤ i₂.val := not_lt.mp (Finset.mem_filter.mp hi₂).2.2
      have hv := congrArg Fin.val h; dsimp only at hv; ext; omega
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj ⊢
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [shiftPrefixPerm_apply_ge ℓ hN w (by dsimp only; omega)]; dsimp only
      have hidx : (⟨ℓ + j.val - ℓ, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
      rw [hidx]; omega

/-- Prefix-shift Bruhat compatibility: $v \le w$ in $\mathfrak{S}_n$ iff
$\iota_\ell(v) \le \iota_\ell(w)$ in $\mathfrak{S}_N$. -/
@[simp] theorem shiftPrefixPerm_bruhatLE_iff {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    {v w : Equiv.Perm (Fin n)} :
    (TauCeti.permCoxeterSystem N).BruhatLE
        (shiftPrefixPerm ℓ hN v) (shiftPrefixPerm ℓ hN w) ↔
      (TauCeti.permCoxeterSystem n).BruhatLE v w := by
  rw [bruhatLE_iff_rankFn_ge, bruhatLE_iff_rankFn_ge]
  refine ⟨fun h a b ha hb ↦ ?_, fun h a b ha hb ↦ ?_⟩
  · have h' := h (ℓ + a) (ℓ + b) (by omega) (by omega)
    rw [rankFn_shiftPrefixPerm, rankFn_shiftPrefixPerm] at h'
    simp only [Nat.add_sub_cancel_left] at h'; omega
  · rw [rankFn_shiftPrefixPerm, rankFn_shiftPrefixPerm]
    have h' := h (a - ℓ) (b - ℓ) (by omega) (by omega); omega

private theorem shiftPrefixPerm_mem_setBn {n N : ℕ} (ℓ : ℕ) (hN : ℓ + n = N)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) : shiftPrefixPerm ℓ hN u ∈ setBn N := by
  refine mem_setBn.mpr fun i ↦ ?_
  by_cases hiℓ : i.val < ℓ
  · rw [shiftPrefixPerm_apply_lt ℓ hN u hiℓ]
  · rw [shiftPrefixPerm_apply_ge ℓ hN u (not_lt.mp hiℓ)]; dsimp only
    have hupar := mem_setBn.mp hu ⟨i.val - ℓ, by omega⟩; dsimp only at hupar; omega

/-- Membership characterization of $\iota_\ell(\mathfrak{A}_{n, h})$ for $2h \le n$. -/
theorem mem_image_shiftPrefixPerm_setAnh {n h : ℕ} (hh : 2 * h ≤ n)
    {v : Equiv.Perm (Fin (2 * (n - h)))} :
    v ∈ (setAnh n h).image (shiftPrefixPerm (n - 2 * h) (by omega)) ↔
      ∃ σ ∈ fixedPrefixPerm (n - h) (n - 2 * h),
        ∃ τ : Equiv.Perm (Fin (n - h)), paramA (n - h) σ τ = v := by
  let k := n - h; let ℓ := n - 2 * h; have hN : ℓ + n = 2 * k := by omega
  change v ∈ (setAnh n h).image (shiftPrefixPerm ℓ hN) ↔
    ∃ σ ∈ fixedPrefixPerm k ℓ, ∃ τ : Equiv.Perm (Fin k), paramA k σ τ = v
  refine ⟨fun hv ↦ ?_, fun ⟨σ, hσ, τ, hparam⟩ ↦ ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    have hvA : shiftPrefixPerm ℓ hN w ∈ setAn (2 * k) := mem_setAn.mpr fun i hi ↦ by
      by_cases hiℓ : i.val < ℓ
      · rw [shiftPrefixPerm_apply_lt ℓ hN w hiℓ]; exact hi
      · rw [shiftPrefixPerm_apply_ge ℓ hN w (not_lt.mp hiℓ)]; dsimp only
        have := mem_setAnh.mp hw ⟨i.val - ℓ, by omega⟩ (by dsimp only; omega); omega
    obtain ⟨⟨σ, τ⟩, hst⟩ := (paramAEquiv k).surjective ⟨shiftPrefixPerm ℓ hN w, hvA⟩
    have hparam : paramA k σ τ = shiftPrefixPerm ℓ hN w := by
      rw [← paramAEquiv_apply_coe k (σ, τ)]; exact congrArg Subtype.val hst
    refine ⟨σ, mem_fixedPrefixPerm.mpr fun j hj ↦ Fin.ext ?_, τ, hparam⟩
    have hjval := congrArg (fun u : Equiv.Perm (Fin (2 * k)) ↦ (u ⟨j.val, by omega⟩).val) hparam
    rwa [paramA_apply_lt σ τ j.isLt,
      shiftPrefixPerm_apply_lt ℓ hN w (by dsimp only; exact hj)] at hjval
  · subst hparam
    have hvfix : paramA k σ τ ∈ fixedPrefixPerm (2 * k) ℓ := mem_fixedPrefixPerm.mpr fun i hi ↦ by
      have hik : i.val < k := by omega
      apply Fin.ext; rw [paramA_apply_lt σ τ hik]; dsimp only
      exact congrArg Fin.val (mem_fixedPrefixPerm.mp hσ ⟨i.val, hik⟩ hi)
    let w : Equiv.Perm (Fin n) := (shiftPrefixEquiv ℓ hN).symm ⟨paramA k σ τ, hvfix⟩
    have hw_eq : shiftPrefixPerm ℓ hN w = paramA k σ τ :=
      congrArg Subtype.val ((shiftPrefixEquiv ℓ hN).apply_symm_apply ⟨paramA k σ τ, hvfix⟩)
    refine Finset.mem_image.mpr ⟨w, mem_setAnh.mpr fun j hj ↦ ?_, hw_eq⟩
    have hjval :=
      congrArg (fun u : Equiv.Perm (Fin (2 * k)) ↦ (u ⟨ℓ + j.val, by omega⟩).val) hw_eq
    rw [shiftPrefixPerm_apply_ge ℓ hN w (by dsimp only; omega),
      paramA_apply_lt σ τ (by dsimp only; omega)] at hjval
    dsimp only at hjval
    have hidx : (⟨ℓ + j.val - ℓ, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
    rw [hidx] at hjval; have := (σ ⟨ℓ + j.val, by omega⟩).isLt; omega

/-- Image of $\mathfrak{A}_{n, h}$ under $\iota_\ell$:
$\iota_\ell(\mathfrak{A}_{n, h}) = \{A_k(\sigma, \tau) \mid \sigma \in \mathfrak{S}_k^{[\ell]},\,
\tau \in \mathfrak{S}_k\}$. -/
theorem image_shiftPrefixPerm_setAnh {n h : ℕ} (hh : 2 * h ≤ n) :
    (setAnh n h).image (shiftPrefixPerm (n - 2 * h) (N := 2 * (n - h)) (by omega)) =
      (fixedPrefixPerm (n - h) (n - 2 * h) ×ˢ Finset.univ).image
        fun p ↦ paramA (n - h) p.1 p.2 := by
  ext v; rw [mem_image_shiftPrefixPerm_setAnh hh]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, Prod.exists]; tauto

/-- Membership characterization of $\iota_\ell(\mathfrak{B}_n)$ for $2h \le n$. -/
theorem mem_image_shiftPrefixPerm_setBn {n h : ℕ} (hh : 2 * h ≤ n)
    {v : Equiv.Perm (Fin (2 * (n - h)))} :
    v ∈ (setBn n).image (shiftPrefixPerm (n - 2 * h) (by omega)) ↔
      ∃ α ∈ fixedPrefixPerm (n - h) ((n - 2 * h + 1) / 2),
        ∃ β ∈ fixedPrefixPerm (n - h) ((n - 2 * h) / 2), paramB (n - h) α β = v := by
  let k := n - h; let ℓ := n - 2 * h; have hN : ℓ + n = 2 * k := by omega
  change v ∈ (setBn n).image (shiftPrefixPerm ℓ hN) ↔
    ∃ α ∈ fixedPrefixPerm k ((ℓ + 1) / 2), ∃ β ∈ fixedPrefixPerm k (ℓ / 2), paramB k α β = v
  refine ⟨fun hv ↦ ?_, fun ⟨α, hα, β, hβ, hparam⟩ ↦ ?_⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨⟨α, β⟩, hab⟩ :=
      (paramBEquiv k).surjective ⟨shiftPrefixPerm ℓ hN u, shiftPrefixPerm_mem_setBn ℓ hN hu⟩
    have hparam : paramB k α β = shiftPrefixPerm ℓ hN u := by
      rw [← paramBEquiv_apply_coe k (α, β)]; exact congrArg Subtype.val hab
    refine ⟨α, mem_fixedPrefixPerm.mpr fun j hj ↦ Fin.ext ?_,
      β, mem_fixedPrefixPerm.mpr fun j hj ↦ Fin.ext ?_, hparam⟩
    · have hjval :=
        congrArg (fun x : Equiv.Perm (Fin (2 * k)) ↦ (x ⟨2 * j.val, by omega⟩).val) hparam
      rw [paramB_apply_even α β (by dsimp only; omega),
        shiftPrefixPerm_apply_lt ℓ hN u (by dsimp only; omega)] at hjval
      dsimp only at hjval
      have hidx : (⟨2 * j.val / 2, by omega⟩ : Fin k) = j := by ext; dsimp only; omega
      rw [hidx] at hjval; omega
    · have hjval :=
        congrArg (fun x : Equiv.Perm (Fin (2 * k)) ↦ (x ⟨2 * j.val + 1, by omega⟩).val) hparam
      rw [paramB_apply_odd α β (by dsimp only; omega),
        shiftPrefixPerm_apply_lt ℓ hN u (by dsimp only; omega)] at hjval
      dsimp only at hjval
      have hidx : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin k) = j := by ext; dsimp only; omega
      rw [hidx] at hjval; omega
  · subst hparam
    have hvfix : paramB k α β ∈ fixedPrefixPerm (2 * k) ℓ := mem_fixedPrefixPerm.mpr fun i hi ↦ by
      apply Fin.ext; rcases Nat.mod_two_eq_zero_or_one i.val with hi0 | hi1
      · rw [paramB_apply_even α β hi0]; dsimp only
        have hfix := congrArg Fin.val (mem_fixedPrefixPerm.mp hα ⟨i.val / 2, by omega⟩
          (by dsimp only; omega)); dsimp only at hfix; omega
      · rw [paramB_apply_odd α β hi1]; dsimp only
        have hfix := congrArg Fin.val (mem_fixedPrefixPerm.mp hβ ⟨i.val / 2, by omega⟩
          (by dsimp only; omega)); dsimp only at hfix; omega
    let u : Equiv.Perm (Fin n) := (shiftPrefixEquiv ℓ hN).symm ⟨paramB k α β, hvfix⟩
    have hu_eq : shiftPrefixPerm ℓ hN u = paramB k α β :=
      congrArg Subtype.val ((shiftPrefixEquiv ℓ hN).apply_symm_apply ⟨paramB k α β, hvfix⟩)
    refine Finset.mem_image.mpr ⟨u, mem_setBn.mpr fun j ↦ ?_, hu_eq⟩
    have hpar := mem_setBn.mp (paramB_mem_setBn α β) ⟨ℓ + j.val, by omega⟩
    rw [← hu_eq, shiftPrefixPerm_apply_ge ℓ hN u (by dsimp only; omega)] at hpar
    dsimp only at hpar
    have hidx : (⟨ℓ + j.val - ℓ, by omega⟩ : Fin n) = j := by ext; dsimp only; omega
    rw [hidx] at hpar; omega

/-- Image of $\mathfrak{B}_n$ under $\iota_\ell$:
$\iota_\ell(\mathfrak{B}_n) = \{B_k(\alpha, \beta) \mid \alpha \in
\mathfrak{S}_k^{[\lceil \ell / 2 \rceil]},\, \beta \in
\mathfrak{S}_k^{[\lfloor \ell / 2 \rfloor]}\}$. -/
theorem image_shiftPrefixPerm_setBn {n h : ℕ} (hh : 2 * h ≤ n) :
    (setBn n).image (shiftPrefixPerm (n - 2 * h) (N := 2 * (n - h)) (by omega)) =
      (fixedPrefixPerm (n - h) ((n - 2 * h + 1) / 2) ×ˢ
          fixedPrefixPerm (n - h) ((n - 2 * h) / 2)).image
        fun p ↦ paramB (n - h) p.1 p.2 := by
  ext v; rw [mem_image_shiftPrefixPerm_setBn hh]
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]; tauto

/-- Embedded inverse inclusion $f_{2k}^{-1}(\iota_\ell(\mathfrak{B}_n)) \subseteq
\iota_\ell(\mathfrak{A}_{n, h})$ for $1 \le h$ and $2h \le n$. -/
theorem fInvMap_shiftPrefixPerm_mem_image_setAnh {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : 2 * h ≤ n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    fInvMap (2 * (n - h)) (shiftPrefixPerm (n - 2 * h) (by omega) u) ∈
      (setAnh n h).image (shiftPrefixPerm (n - 2 * h) (by omega)) := by
  let k := n - h; let ℓ := n - 2 * h; have hN : ℓ + n = 2 * k := by omega
  obtain ⟨α, hα, β, hβ, hB⟩ :=
    (mem_image_shiftPrefixPerm_setBn hh₂).mp (Finset.mem_image_of_mem _ hu)
  have huB : shiftPrefixPerm ℓ hN u ∈ setBn (2 * k) := shiftPrefixPerm_mem_setBn ℓ hN hu
  let w := fInvMap (2 * k) (shiftPrefixPerm ℓ hN u)
  obtain ⟨⟨σ, τ⟩, hst⟩ := (paramAEquiv k).surjective ⟨w, fInvMap_mem_setAn huB⟩
  have hA : paramA k σ τ = w := by
    rw [← paramAEquiv_apply_coe k (σ, τ)]; exact congrArg Subtype.val hst
  have hF : paramF k σ τ = (α, β) := by
    rw [paramF_eq_iff, hA]; exact (fMap_fInvMap huB).trans hB.symm
  exact (mem_image_shiftPrefixPerm_setAnh hh₂).mpr
    ⟨σ, fixedPrefixPerm_of_paramF (by omega) hF hα hβ, τ, hA⟩

/-! ### Section 4: `RU` Symmetry, the Injection `gMap`, and the General `h` TNN Inequality -/

/-- $RU$ maps $\mathfrak{A}_{n, h}$ into $\mathfrak{A}_{n, n - h}$ whenever $h \le n$. -/
theorem mapRU_mem_setAnh {n h : ℕ} (hh : h ≤ n) {w : Equiv.Perm (Fin n)}
    (hw : w ∈ setAnh n h) : mapRU w ∈ setAnh n (n - h) := by
  refine mem_setAnh.mpr fun i hi ↦ ?_
  have hge : ¬ (w (Fin.rev i)).val < h := by
    rw [(mem_setAnh_iff_lt_iff.mp hw) (Fin.rev i), Fin.val_rev]; omega
  have hwlt := (w (Fin.rev i)).isLt; rw [mapRU_apply, Fin.val_rev]; omega

theorem mapRU_mem_setAnh_iff {n h : ℕ} (hh : h ≤ n) {w : Equiv.Perm (Fin n)} :
    mapRU w ∈ setAnh n (n - h) ↔ w ∈ setAnh n h := by
  refine ⟨fun hru ↦ ?_, mapRU_mem_setAnh hh⟩
  have h' := mapRU_mem_setAnh (n := n) (h := n - h) (by omega) hru
  rwa [mapRU_mapRU, show n - (n - h) = h by omega] at h'

/-- $RU$ restricts to a bijection between $\mathfrak{A}_{n, h}$ and $\mathfrak{A}_{n, n - h}$. -/
theorem bijOn_mapRU_setAnh {n h : ℕ} (hh : h ≤ n) :
    Set.BijOn (mapRU (n := n)) (setAnh n h) (setAnh n (n - h)) :=
  ⟨fun _ hw ↦ mapRU_mem_setAnh hh hw, (mapRU_involutive n).injective.injOn,
    fun w hw ↦ ⟨mapRU w, (mapRU_mem_setAnh_iff hh).mp (by rwa [mapRU_mapRU]), mapRU_mapRU w⟩⟩

/-- Bundled equivalence $\mathfrak{A}_{n, h} \simeq \mathfrak{A}_{n, n - h}$ induced by $RU$. -/
def mapRUSetAnhEquiv {n h : ℕ} (hh : h ≤ n) :
    {w // w ∈ setAnh n h} ≃ {w // w ∈ setAnh n (n - h)} where
  toFun w := ⟨mapRU w.1, mapRU_mem_setAnh hh w.2⟩
  invFun w := ⟨mapRU w.1, (mapRU_mem_setAnh_iff hh).mp (by rw [mapRU_mapRU]; exact w.2)⟩
  left_inv w := Subtype.ext (mapRU_mapRU w.1)
  right_inv w := Subtype.ext (mapRU_mapRU w.1)

private def gMapLower {n h : ℕ} (hh : 2 * h ≤ n) (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  let v := fInvMap (2 * (n - h)) (shiftPrefixPerm (n - 2 * h) (by omega) u)
  if hv : v ∈ fixedPrefixPerm (2 * (n - h)) (n - 2 * h) then
    (shiftPrefixEquiv (n - 2 * h) (by omega)).symm ⟨v, hv⟩ else 1

/-- Unbalanced Bruhat-decreasing map $g_{n, h} : \mathfrak{S}_n \to \mathfrak{S}_n$, defined on
$\mathfrak{B}_n$ via $\iota_\ell^{-1}(f_{2k}^{-1}(\iota_\ell(u)))$ for $2h \le n$ and extended to
$2h > n$ by $g_{n, h}(u) = (g_{n, n - h}(u^{RU}))^{RU}$. -/
def gMap (n h : ℕ) (u : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if hh : 2 * h ≤ n then gMapLower hh u
  else mapRU (gMapLower (h := n - h) (by omega) (mapRU u))

/-- Characterizing equation $\iota_\ell(g_{n, h}(u)) = f_{2k}^{-1}(\iota_\ell(u))$ for $1 \le h$,
$2h \le n$, and $u \in \mathfrak{B}_n$. -/
theorem shiftPrefixPerm_gMap {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : 2 * h ≤ n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    shiftPrefixPerm (n - 2 * h) (N := 2 * (n - h)) (by omega) (gMap n h u) =
      fInvMap (2 * (n - h)) (shiftPrefixPerm (n - 2 * h) (by omega) u) := by
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp (fInvMap_shiftPrefixPerm_mem_image_setAnh hh₁ hh₂ hu)
  have hv := hw ▸ shiftPrefixPerm_mem_fixedPrefixPerm (n - 2 * h) (N := 2 * (n - h)) (by omega) w
  have hg : gMap n h u = (shiftPrefixEquiv (n - 2 * h) (by omega)).symm ⟨_, hv⟩ := by
    simp [gMap, gMapLower, hh₂, hv]
  rw [hg]; exact congrArg Subtype.val ((shiftPrefixEquiv _ _).apply_symm_apply ⟨_, hv⟩)

/-- Upper-range symmetry $g_{n, h}(u) = (g_{n, n - h}(u^{RU}))^{RU}$ whenever $2h > n$. -/
theorem gMap_gt_half {n h : ℕ} (hh : n < 2 * h) (u : Equiv.Perm (Fin n)) :
    gMap n h u = mapRU (gMap n (n - h) (mapRU u)) := by
  simp [gMap, not_le.mpr hh, show 2 * (n - h) ≤ n by omega]

/-- Worked $n = 5, h = 2$ example verifying $g_{5, 2}(52341) = 21534 \in \mathfrak{A}_{5, 2}$ via
$52341 \xmapsto{\iota_1} 163452 \xmapsto{f_6^{-1}} 132645 \xmapsto{\iota_1^{-1}} 21534$. -/
theorem example_gMap_five_two :
    let u : Equiv.Perm (Fin 5) := Equiv.swap 0 4
    let w : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 4
    u ∈ setBn 5 ∧ iotaEmbed 1 u = Equiv.swap 1 5 ∧ fInvMap 6 (iotaEmbed 1 u) = iotaEmbed 1 w ∧
      gMap 5 2 u = w ∧ gMap 5 2 u ∈ setAnh 5 2 := by
  dsimp only
  let u : Equiv.Perm (Fin 5) := Equiv.swap 0 4
  let w : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 4 * Equiv.swap 3 4
  have hu : u ∈ setBn 5 := mem_setBn.mpr (by decide)
  have hw6 : iotaEmbed 1 w ∈ setAn 6 := mem_setAn.mpr (by decide)
  have hf6 : fMap 6 (iotaEmbed 1 w) = iotaEmbed 1 u := by decide
  have hfinv : fInvMap 6 (iotaEmbed 1 u) = iotaEmbed 1 w := by rw [← hf6, fInvMap_fMap hw6]
  have hg : gMap 5 2 u = w := shiftPrefixPerm_injective 1 rfl
    ((shiftPrefixPerm_gMap (h := 2) (by decide) (by decide) hu).trans hfinv)
  exact ⟨hu, by decide, hfinv, hg, hg ▸ mem_setAnh.mpr (by decide)⟩

/-- For $1 \le h$, $2h \le n$, and $u \in \mathfrak{B}_n$, $g_{n, h}(u) \in
\mathfrak{A}_{n, h}$. -/
theorem gMap_mem_setAnh_lower {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : 2 * h ≤ n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) : gMap n h u ∈ setAnh n h := by
  obtain ⟨w, hw, hweq⟩ :=
    Finset.mem_image.mp (fInvMap_shiftPrefixPerm_mem_image_setAnh hh₁ hh₂ hu)
  exact shiftPrefixPerm_injective (n - 2 * h) (by omega)
    ((shiftPrefixPerm_gMap hh₁ hh₂ hu).trans hweq.symm) ▸ hw

/-- Injectivity of $g_{n, h}$ on $\mathfrak{B}_n$ in the lower range $1 \le h$ and $2h \le n$. -/
theorem gMap_injOn_lower {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : 2 * h ≤ n) :
    Set.InjOn (gMap n h) (setBn n) := fun u hu v hv huv ↦ by
  have hu' : u ∈ setBn n := Finset.mem_coe.mp hu; have hv' : v ∈ setBn n := Finset.mem_coe.mp hv
  have hshift := congrArg (shiftPrefixPerm (n - 2 * h) (N := 2 * (n - h)) (by omega)) huv
  rw [shiftPrefixPerm_gMap hh₁ hh₂ hu', shiftPrefixPerm_gMap hh₁ hh₂ hv'] at hshift
  have hf := congrArg (fMap (2 * (n - h))) hshift
  rw [fMap_fInvMap (shiftPrefixPerm_mem_setBn _ _ hu'),
    fMap_fInvMap (shiftPrefixPerm_mem_setBn _ _ hv')] at hf
  exact shiftPrefixPerm_injective (n - 2 * h) (by omega) hf

/-- Strong Bruhat dominance $g_{n, h}(u) \le u$ on $\mathfrak{B}_n$ for $1 \le h$ and
$2h \le n$. -/
theorem gMap_bruhatLE_lower {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : 2 * h ≤ n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    (TauCeti.permCoxeterSystem n).BruhatLE (gMap n h u) u := by
  rw [← shiftPrefixPerm_bruhatLE_iff (n - 2 * h) (N := 2 * (n - h)) (by omega),
    shiftPrefixPerm_gMap hh₁ hh₂ hu]
  have huB := shiftPrefixPerm_mem_setBn (n - 2 * h) (N := 2 * (n - h)) (by omega) hu
  have hle := bruhatLE_fMap (fInvMap_mem_setAn huB); rwa [fMap_fInvMap huB] at hle

/-- Well-definedness $g_{n, h}(u) \in \mathfrak{A}_{n, h}$ for $1 \le h < n$ and
$u \in \mathfrak{B}_n$. -/
theorem gMap_mem_setAnh {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) : gMap n h u ∈ setAnh n h := by
  by_cases hlow : 2 * h ≤ n
  · exact gMap_mem_setAnh_lower hh₁ hlow hu
  · rw [gMap_gt_half (not_le.mp hlow)]
    simpa [show n - (n - h) = h by omega] using mapRU_mem_setAnh (by omega)
      (gMap_mem_setAnh_lower (n := n) (h := n - h) (by omega) (by omega) (mapRU_mem_setBn hu))

/-- **General injectivity of $g_{n, h}$**: for $1 \le h < n$, $g_{n, h}$ is injective on
$\mathfrak{B}_n$. -/
theorem gMap_injOn {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n) : Set.InjOn (gMap n h) (setBn n) := by
  by_cases hlow : 2 * h ≤ n
  · exact gMap_injOn_lower hh₁ hlow
  · intro u hu v hv huv
    rw [gMap_gt_half (not_le.mp hlow), gMap_gt_half (not_le.mp hlow)] at huv
    exact (mapRU_involutive n).injective <|
      gMap_injOn_lower (n := n) (h := n - h) (by omega) (by omega)
        (Finset.mem_coe.mpr (mapRU_mem_setBn (Finset.mem_coe.mp hu)))
        (Finset.mem_coe.mpr (mapRU_mem_setBn (Finset.mem_coe.mp hv)))
        ((mapRU_involutive n).injective huv)

/-- **General Bruhat dominance of $g_{n, h}$**: for $1 \le h < n$ and $u \in \mathfrak{B}_n$,
$g_{n, h}(u) \le u$ in strong Bruhat order. -/
theorem gMap_bruhatLE {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n)
    {u : Equiv.Perm (Fin n)} (hu : u ∈ setBn n) :
    (TauCeti.permCoxeterSystem n).BruhatLE (gMap n h u) u := by
  by_cases hlow : 2 * h ≤ n
  · exact gMap_bruhatLE_lower hh₁ hlow hu
  · rw [gMap_gt_half (not_le.mp hlow)]
    simpa [mapRU_mapRU] using mapRU_bruhatLE
      (gMap_bruhatLE_lower (n := n) (h := n - h) (by omega) (by omega) (mapRU_mem_setBn hu))

/-- Bundled Bruhat-decreasing embedding $g_{n, h} : \mathfrak{B}_n \hookrightarrow
\mathfrak{A}_{n, h}$ for $1 \le h < n$. -/
def gEmbedding {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n) :
    {u // u ∈ setBn n} ↪ {w // w ∈ setAnh n h} where
  toFun u := ⟨gMap n h u.1, gMap_mem_setAnh hh₁ hh₂ u.2⟩
  inj' u v huv := Subtype.ext (gMap_injOn hh₁ hh₂ u.2 v.2 (congrArg Subtype.val huv))

@[simp] theorem gEmbedding_apply_coe {n h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n)
    (u : {u // u ∈ setBn n}) : (gEmbedding hh₁ hh₂ u).1 = gMap n h u.1 := by rfl

private theorem prod_perm_nonneg_of_isTotallyNonneg {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (w : Equiv.Perm (Fin n)) :
    0 ≤ ∏ i : Fin n, A i (w i) :=
  Finset.prod_nonneg fun i _ ↦
    ((Matrix.isTotallyNonnegRect_iff_isTotallyNonneg A).mpr hA).entry_nonneg i (w i)

/-- **General $h$ TNN Permanental Inequality Theorem** ($1 \le h < n$): for every $n \times n$
totally nonnegative matrix $A$ and every $h \in [1, n - 1]$,
$\mathrm{perm}(A_{[1, n] \cap 2\mathbb{Z}, [1, n] \cap 2\mathbb{Z}})
\mathrm{perm}(A_{[1, n] \setminus 2\mathbb{Z}, [1, n] \setminus 2\mathbb{Z}}) \le
\mathrm{perm}(A_{[1, h], [1, h]}) \mathrm{perm}(A_{[h + 1, n], [h + 1, n]})$. -/
theorem permanent_even_odd_le_prefix_of_mem {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg)
    {h : ℕ} (hh₁ : 1 ≤ h) (hh₂ : h < n) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  rw [permanent_evenOneBased_mul_compl, permanent_prefix_mul_compl]
  calc
    ∑ u ∈ setBn n, ∏ i : Fin n, A i (u i)
      ≤ ∑ u ∈ setBn n, ∏ i : Fin n, A i (gMap n h u i) :=
        Finset.sum_le_sum fun u hu ↦ hA.prod_perm_le_of_bruhatLE (gMap_bruhatLE hh₁ hh₂ hu)
    _ = ∑ w ∈ (setBn n).image (gMap n h), ∏ i : Fin n, A i (w i) :=
        (Finset.sum_image (f := fun w : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, A i (w i))
          (gMap_injOn hh₁ hh₂)).symm
    _ ≤ ∑ w ∈ setAnh n h, ∏ i : Fin n, A i (w i) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ ?_)
          fun w _ _ ↦ prod_perm_nonneg_of_isTotallyNonneg hA w
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact gMap_mem_setAnh hh₁ hh₂ hu

/-- Unconditional complementary prefix permanental inequality for every $h \in \mathbb{N}$ and
every $n \times n$ totally nonnegative matrix $A$. -/
theorem permanent_even_odd_le_prefix {n : ℕ} {R : Type*}
    [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : A.IsTotallyNonneg) (h : ℕ) :
    (A.submatrix ((evenOneBasedFinset n).orderEmbOfFin rfl)
        ((evenOneBasedFinset n).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)
        ((evenOneBasedFinset n)ᶜ.orderEmbOfFin rfl)).permanent ≤
    (A.submatrix ((prefixFinset n h).orderEmbOfFin rfl)
        ((prefixFinset n h).orderEmbOfFin rfl)).permanent *
      (A.submatrix ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)
        ((prefixFinset n h)ᶜ.orderEmbOfFin rfl)).permanent := by
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [permanent_evenOneBased_mul_compl, permanent_prefix_mul_compl, setAnh_zero]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun w _ _ ↦ prod_perm_nonneg_of_isTotallyNonneg hA w
  · rcases lt_or_ge h n with hhn | hnh
    · exact permanent_even_odd_le_prefix_of_mem hA (Nat.pos_of_ne_zero hh0) hhn
    · rw [permanent_evenOneBased_mul_compl, permanent_prefix_mul_compl, setAnh_of_le hnh]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun w _ _ ↦ prod_perm_nonneg_of_isTotallyNonneg hA w

/-- Unbalanced non-vacuity witness on $n = 5$: for the $5 \times 5$ totally nonnegative step
matrix $A_{i, j} = 2$ if $i = j = 0$ else $1$, the even/odd permanent product equals $16$, while
the unbalanced prefix permanent products at $h = 1$ and $h = 4$ equal $48$ and $30$. -/
theorem example_unbalanced_permanent_five_one :
    let A : Matrix (Fin 5) (Fin 5) ℝ := Matrix.rankStepMatrix 5 0 0
    A.IsTotallyNonneg ∧
      (A.submatrix ((evenOneBasedFinset 5).orderEmbOfFin rfl)
          ((evenOneBasedFinset 5).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((evenOneBasedFinset 5)ᶜ.orderEmbOfFin rfl)
          ((evenOneBasedFinset 5)ᶜ.orderEmbOfFin rfl)).permanent = 16 ∧
      (A.submatrix ((prefixFinset 5 1).orderEmbOfFin rfl)
          ((prefixFinset 5 1).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((prefixFinset 5 1)ᶜ.orderEmbOfFin rfl)
          ((prefixFinset 5 1)ᶜ.orderEmbOfFin rfl)).permanent = 48 ∧
      (A.submatrix ((prefixFinset 5 4).orderEmbOfFin rfl)
          ((prefixFinset 5 4).orderEmbOfFin rfl)).permanent *
        (A.submatrix ((prefixFinset 5 4)ᶜ.orderEmbOfFin rfl)
          ((prefixFinset 5 4)ᶜ.orderEmbOfFin rfl)).permanent = 30 := by
  dsimp only
  have hsum (S : Finset (Equiv.Perm (Fin 5))) :
      ∑ w ∈ S, ∏ i : Fin 5, Matrix.rankStepMatrix (R := ℝ) 5 0 0 i (w i) =
        ((∑ w ∈ S, 2 ^ (if w 0 = 0 then 1 else 0) : ℕ) : ℝ) := by
    simp only [Matrix.prod_rankStepMatrix_eq_two_pow]; push_cast
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [show (Finset.Iic (0 : Fin 5)) = {0} by decide]
    simp only [Finset.card_filter, Finset.sum_singleton, Fin.le_zero_iff]
  refine ⟨Matrix.rankStepMatrix_isTotallyNonneg 5 0 0, ?_, ?_, ?_⟩
  · rw [permanent_evenOneBased_mul_compl, hsum,
      show (∑ u ∈ setBn 5, 2 ^ (if u 0 = 0 then 1 else 0)) = 16 by decide]; norm_num
  · rw [permanent_prefix_mul_compl, hsum,
      show (∑ w ∈ setAnh 5 1, 2 ^ (if w 0 = 0 then 1 else 0)) = 48 by decide]; norm_num
  · rw [permanent_prefix_mul_compl, hsum,
      show (∑ w ∈ setAnh 5 4, 2 ^ (if w 0 = 0 then 1 else 0)) = 30 by decide]; norm_num

end Papers.arxiv_2610_04809
