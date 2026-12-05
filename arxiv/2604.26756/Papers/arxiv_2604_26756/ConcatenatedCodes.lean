module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2604_26756.LocalityDefs

/-!
# Concatenated Integer Codes and Their Parameters

Formalization of concatenated integer codes and their parameter bounds from Section 4 ("Some
families of codes with locality", paragraph "Concatenated codes", lines 721–760) of Giulia
Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, *Locality for codes over integers*
(`arXiv:2604.26756v1`), inside `namespace Papers.arxiv_2604_26756`:
- **Definition 9** (lines 727–733): `concatModuli`, `concatWord`, `concatCode`,
  `exists_injective_concat_map`, `concatCode_slice_mem`.
- **Proposition 4.2(i)–(iv)** (lines 750–760): `amplitude_concatModuli`, `concatWord_injective`,
  `card_concatCode`, `weightedDist_concatWord`, `minDist_le_coordWeight_le_sup_pow_card_support`,
  `minDist_pow_card_support_le_weightedDist_concatWord`, `minDist_concatCode_log_ge`,
  `minDist_concatCode_log_ge_of_const_moduli`, `concatCounterexampleOuterModuli`,
  `concatCounterexampleInnerModuli`, `concat_minDist_lt_qmin_bound_counterexample`,
  `HasLocality.concatCode`, `concatCode_nondegenerate_witness`.
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Definition 9: Concatenated integer codes -/

/-- The concatenated modulus vector on `ι_out × ι_in`, assigning the inner modulus `ℓ p.2` to each
coordinate pair `p = (i, j)`. -/
abbrev concatModuli (ι_out : Type*) {ι_in : Type*} (ℓ : ι_in → ℕ) :
    ι_out × ι_in → ℕ := fun p ↦ ℓ p.2

theorem concatModuli_def (ι_out : Type*) {ι_in : Type*} (ℓ : ι_in → ℕ) :
    concatModuli ι_out ℓ = fun p ↦ ℓ p.2 := by rfl

theorem concatModuli_apply (ι_out : Type*) {ι_in : Type*} (ℓ : ι_in → ℕ) (p : ι_out × ι_in) :
    concatModuli ι_out ℓ p = ℓ p.2 := by rfl

/-- Every coordinate value `(c i).val` of `c : CodeSpace q` is strictly less than
`q_max = Finset.univ.sup' Finset.univ_nonempty q` when all moduli satisfy `1 ≤ q i`. -/
theorem val_lt_sup_moduli {ι_out : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} (hq : ∀ i, 1 ≤ q i) (c : CodeSpace q) (i : ι_out) :
    (c i).val < Finset.univ.sup' Finset.univ_nonempty q := by
  have : NeZero (q i) := ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hq i))⟩
  exact lt_of_lt_of_le (ZMod.val_lt (c i)) (Finset.le_sup' q (Finset.mem_univ i))

/-- Concatenated encoding of an outer codeword `c : CodeSpace q` via an encoding map
`φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in`. -/
def concatWord {ι_out ι_in : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    (hq : ∀ i, 1 ≤ q i) (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in)
    (c : CodeSpace q) : CodeSpace (concatModuli ι_out ℓ) :=
  fun p ↦ (φ ⟨(c p.1).val, val_lt_sup_moduli hq c p.1⟩).1 p.2

theorem concatWord_def {ι_out ι_in : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    (hq : ∀ i, 1 ≤ q i) (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in)
    (c : CodeSpace q) :
    concatWord hq φ c =
      fun p : ι_out × ι_in ↦ (φ ⟨(c p.1).val, val_lt_sup_moduli hq c p.1⟩).1 p.2 := by rfl

@[simp, grind =]
theorem concatWord_apply {ι_out ι_in : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    (hq : ∀ i, 1 ≤ q i) (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in)
    (c : CodeSpace q) (p : ι_out × ι_in) :
    concatWord hq φ c p = (φ ⟨(c p.1).val, val_lt_sup_moduli hq c p.1⟩).1 p.2 := by rfl

/-- **Definition 9**: The concatenated integer code
$\mathcal{C}_{\mathrm{in}} \circ_\phi \mathcal{C}_{\mathrm{out}} =
\{(\phi(c_1), \dots, \phi(c_n)) \mid c \in \mathcal{C}_{\mathrm{out}}\}$
of an outer code `C_out : Finset (CodeSpace q)` and an inner code `C_in : Finset (CodeSpace ℓ)`
with encoding map `φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in`. -/
def concatCode {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    (hq : ∀ i, 1 ≤ q i) (C_in : Finset (CodeSpace ℓ)) (C_out : Finset (CodeSpace q))
    (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in) :
    Finset (CodeSpace (concatModuli ι_out ℓ)) :=
  C_out.image (concatWord hq φ)

theorem concatCode_def {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    (hq : ∀ i, 1 ≤ q i) (C_in : Finset (CodeSpace ℓ)) (C_out : Finset (CodeSpace q))
    (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in) :
    concatCode hq C_in C_out φ = C_out.image (concatWord hq φ) := by rfl

@[simp, grind =]
theorem mem_concatCode {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    {hq : ∀ i, 1 ≤ q i} {C_in : Finset (CodeSpace ℓ)} {C_out : Finset (CodeSpace q)}
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    {u : CodeSpace (concatModuli ι_out ℓ)} :
    u ∈ concatCode hq C_in C_out φ ↔ ∃ c ∈ C_out, concatWord hq φ c = u := by
  simp [concatCode_def]

/-- When `q_max ≤ C_in.card`, there exists an injective encoding map
`φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in`. -/
theorem exists_injective_concat_map {ι_out ι_in : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} (C_in : Finset (CodeSpace ℓ))
    (hcard : Finset.univ.sup' Finset.univ_nonempty q ≤ C_in.card) :
    ∃ φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in, Function.Injective φ :=
  ⟨C_in.equivFin.symm ∘ Fin.castLE hcard,
    C_in.equivFin.symm.injective.comp (Fin.castLE_injective hcard)⟩

/-- Every outer-coordinate block `j ↦ u (i, j)` of a codeword `u ∈ concatCode hq C_in C_out φ`
belongs to the inner code `C_in`. -/
theorem concatCode_slice_mem {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in]
    [Nonempty ι_out] {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    {hq : ∀ i, 1 ≤ q i} {C_in : Finset (CodeSpace ℓ)} {C_out : Finset (CodeSpace q)}
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    {u : CodeSpace (concatModuli ι_out ℓ)} (hu : u ∈ concatCode hq C_in C_out φ) (i : ι_out) :
    (fun j : ι_in ↦ u (i, j)) ∈ C_in := by
  rcases mem_concatCode.mp hu with ⟨c, _, rfl⟩
  exact (φ ⟨(c i).val, val_lt_sup_moduli hq c i⟩).2

/-! ### Proposition 4.2: Amplitude, cardinality, minimum distance, and locality -/

/-- **Proposition 4.2(i)**: The amplitude of the concatenated ambient space
`CodeSpace (concatModuli ι_out ℓ)` is
$N_{\mathrm{in}}^n = (\mathrm{amplitude}\ \ell)^{|\iota_{\mathrm{out}}|}$. -/
theorem amplitude_concatModuli (ι_out : Type*) {ι_in : Type*} [Fintype ι_out] [Fintype ι_in]
    (ℓ : ι_in → ℕ) :
    amplitude (concatModuli ι_out ℓ) = amplitude ℓ ^ Fintype.card ι_out := by
  simp [amplitude_def, concatModuli, Fintype.prod_prod_type]

/-- When `φ` is injective, the concatenated encoding map `concatWord hq φ` is injective on
`CodeSpace q`. -/
theorem concatWord_injective {ι_out ι_in : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    {hq : ∀ i, 1 ≤ q i} {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    (hφ : Function.Injective φ) :
    Function.Injective (concatWord hq φ) := by
  intro a b h; ext i
  have : NeZero (q i) := ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hq i))⟩
  have hφeq :
      φ ⟨(a i).val, val_lt_sup_moduli hq a i⟩ = φ ⟨(b i).val, val_lt_sup_moduli hq b i⟩ :=
    Subtype.ext (funext (fun j ↦ by simpa only [concatWord_apply] using congr_fun h (i, j)))
  exact ZMod.val_injective (q i) (Fin.val_eq_of_eq (hφ hφeq))

/-- **Proposition 4.2(ii)**: The cardinality of the concatenated code `concatCode hq C_in C_out φ`
equals `C_out.card`. -/
theorem card_concatCode {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    (hq : ∀ i, 1 ≤ q i) (C_in : Finset (CodeSpace ℓ)) (C_out : Finset (CodeSpace q))
    (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in)
    (hφ : Function.Injective φ) :
    (concatCode hq C_in C_out φ).card = C_out.card := by
  rw [concatCode_def, Finset.card_image_of_injective _ (concatWord_injective hφ)]

/-- The weighted distance between two concatenated codewords factors as the product of inner
weighted distances across all outer coordinates. -/
theorem weightedDist_concatWord {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in]
    [Nonempty ι_out] {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    (hq : ∀ i, 1 ≤ q i) (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in)
    (a b : CodeSpace q) :
    weightedDist (concatModuli ι_out ℓ) (concatWord hq φ a) (concatWord hq φ b) =
      ∏ i : ι_out, weightedDist ℓ (φ ⟨(a i).val, val_lt_sup_moduli hq a i⟩).1
        (φ ⟨(b i).val, val_lt_sup_moduli hq b i⟩).1 := by
  classical
  simp [weightedDist_eq_prod_ne, Finset.prod_filter, Fintype.prod_prod_type]

/-- Outer disagreement-count bridge for Proposition 4.2(iii): for any two distinct outer codewords
`a, b ∈ C_out`, their disagreement support `Δ = support (a - b)` satisfies
$D_{\mathrm{out}} \le \mathrm{wt}_q(\Delta) \le q_{\max}^{|\Delta|}$. -/
theorem minDist_le_coordWeight_le_sup_pow_card_support
    {ι_out : Type*} [Fintype ι_out] [Nonempty ι_out]
    {q : ι_out → ℕ} {C_out : Finset (CodeSpace q)} {a b : CodeSpace q}
    (ha : a ∈ C_out) (hb : b ∈ C_out) (hab : a ≠ b) :
    minDist q C_out ≤ coordWeight q (support (a - b)) ∧
      coordWeight q (support (a - b)) ≤
        (Finset.univ.sup' Finset.univ_nonempty q) ^ (support (a - b)).card := by
  refine ⟨by rw [← weight_def, ← weightedDist_def]; exact minDist_le_weightedDist ha hb hab, ?_⟩
  rw [coordWeight_def, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun i _ ↦ Finset.le_sup' q (Finset.mem_univ i))

/-- Inner disagreement-count bridge for Proposition 4.2(iii): for any two outer vectors
`a, b : CodeSpace q` with disagreement support `Δ = support (a - b)`,
$D_{\mathrm{in}}^{|\Delta|} \le D(\mathrm{concatWord}\ h_q\ \phi\ a,
\mathrm{concatWord}\ h_q\ \phi\ b)$. -/
theorem minDist_pow_card_support_le_weightedDist_concatWord
    {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ} {C_in : Finset (CodeSpace ℓ)}
    (hq : ∀ i, 1 ≤ q i) (hℓ : ∀ j, 1 ≤ ℓ j)
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    (hφ : Function.Injective φ) (a b : CodeSpace q) :
    minDist ℓ C_in ^ (support (a - b)).card ≤
      weightedDist (concatModuli ι_out ℓ) (concatWord hq φ a) (concatWord hq φ b) := by
  rw [weightedDist_concatWord, ← Finset.prod_const]
  refine (Finset.prod_le_prod fun i hi ↦ ?_).trans
    (Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) fun _ _ _ ↦
      weightedDist_pos (fun j ↦ lt_of_lt_of_le Nat.zero_lt_one (hℓ j)) _ _)
  rw [support_sub_eq_filter_ne, Finset.mem_filter] at hi
  have : NeZero (q i) := ⟨ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (hq i))⟩
  have hne : (a i).val ≠ (b i).val := fun h ↦ hi.2 (ZMod.val_injective (q i) h)
  exact minDist_le_weightedDist (φ ⟨(a i).val, val_lt_sup_moduli hq a i⟩).2
    (φ ⟨(b i).val, val_lt_sup_moduli hq b i⟩).2
    (fun h ↦ hne (Fin.val_eq_of_eq (hφ (Subtype.ext h))))

/-- **Proposition 4.2(iii)** (Sharp general minimum distance bound for concatenated codes):
$\log D(\mathcal{C}_{\mathrm{in}} \circ_\phi \mathcal{C}_{\mathrm{out}}) \ge
(\log D_{\mathrm{in}})(\log D_{\mathrm{out}} / \log q_{\max})$. -/
theorem minDist_concatCode_log_ge {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in]
    [Nonempty ι_out] {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    {C_in : Finset (CodeSpace ℓ)} {C_out : Finset (CodeSpace q)}
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    (hq : ∀ i, 2 ≤ q i) (hℓ : ∀ j, 2 ≤ ℓ j) (hC_out : 2 ≤ C_out.card)
    (hφ : Function.Injective φ) :
    Real.log (minDist ℓ C_in : ℝ) *
        (Real.log (minDist q C_out : ℝ) /
          Real.log ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ)) ≤
      Real.log (minDist (concatModuli ι_out ℓ)
        (concatCode (fun i ↦ (by decide : 1 ≤ 2).trans (hq i)) C_in C_out φ) : ℝ) := by
  let hq1 : ∀ i, 1 ≤ q i := fun i ↦ (by decide : 1 ≤ 2).trans (hq i)
  have hℓ1 : ∀ j, 1 ≤ ℓ j := fun j ↦ (by decide : 1 ≤ 2).trans (hℓ j)
  obtain ⟨u, hu, v, hv, huv, hmin⟩ := exists_mem_minDist
    (by rwa [card_concatCode hq1 C_in C_out φ hφ])
  rcases mem_concatCode.mp hu with ⟨a, ha, rfl⟩
  rcases mem_concatCode.mp hv with ⟨b, hb, rfl⟩
  have hab : a ≠ b := fun h ↦ huv (congrArg (concatWord hq1 φ) h)
  let q_max := Finset.univ.sup' Finset.univ_nonempty q
  obtain ⟨i₀⟩ := ‹Nonempty ι_out›
  have hq_max_ge2 : 2 ≤ q_max := (hq i₀).trans (Finset.le_sup' q (Finset.mem_univ i₀))
  have hC_in2 : 2 ≤ C_in.card := by
    have hle := Fintype.card_le_of_injective φ hφ
    simp only [Fintype.card_fin, Fintype.card_coe] at hle; exact hq_max_ge2.trans hle
  have hD_out_pos : (0 : ℝ) < (minDist q C_out : ℝ) :=
    Nat.cast_pos.mpr (minDist_pos hC_out fun i ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq i))
  have hD_in_ge1 : (1 : ℝ) ≤ (minDist ℓ C_in : ℝ) :=
    Nat.one_le_cast.mpr (le_of_lt (one_lt_minDist hC_in2 hℓ))
  have houter := minDist_le_coordWeight_le_sup_pow_card_support ha hb hab
  have hpow_pos : (0 : ℝ) < ((minDist ℓ C_in ^ (support (a - b)).card : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; exact pow_pos (lt_of_lt_of_le zero_lt_one hD_in_ge1) _
  calc Real.log (minDist ℓ C_in : ℝ) * (Real.log (minDist q C_out : ℝ) / Real.log (q_max : ℝ))
      ≤ Real.log (minDist ℓ C_in : ℝ) * ((support (a - b)).card : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg hD_in_ge1)
        rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast (by omega : 1 < q_max)))]
        simpa [Nat.cast_pow, Real.log_pow] using
          Real.log_le_log hD_out_pos (Nat.cast_le.mpr (houter.1.trans houter.2))
    _ = ((support (a - b)).card : ℝ) * Real.log (minDist ℓ C_in : ℝ) := mul_comm _ _
    _ ≤ Real.log (minDist (concatModuli ι_out ℓ) (concatCode hq1 C_in C_out φ) : ℝ) := by
        simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log hpow_pos
          (Nat.cast_le.mpr
            (hmin ▸ minDist_pow_card_support_le_weightedDist_concatWord hq1 hℓ1 hφ a b))

/-- When the outer moduli are uniform ($q_{\min} = q_{\max}$), the literal minimum distance bound
$\log D \ge (\log D_{\mathrm{in}})(\log D_{\mathrm{out}} / \log q_{\min})$ of Proposition 4.2(iii)
holds. -/
theorem minDist_concatCode_log_ge_of_const_moduli
    {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    {C_in : Finset (CodeSpace ℓ)} {C_out : Finset (CodeSpace q)}
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in}
    (hq : ∀ i, 2 ≤ q i) (hℓ : ∀ j, 2 ≤ ℓ j) (hC_out : 2 ≤ C_out.card)
    (hconst : Finset.univ.inf' Finset.univ_nonempty q = Finset.univ.sup' Finset.univ_nonempty q)
    (hφ : Function.Injective φ) :
    Real.log (minDist ℓ C_in : ℝ) *
        (Real.log (minDist q C_out : ℝ) /
          Real.log ((Finset.univ.inf' Finset.univ_nonempty q : ℕ) : ℝ)) ≤
      Real.log (minDist (concatModuli ι_out ℓ)
        (concatCode (fun i ↦ (by decide : 1 ≤ 2).trans (hq i)) C_in C_out φ) : ℝ) := by
  rw [hconst]; exact minDist_concatCode_log_ge hq hℓ hC_out hφ

/-! ### Counterexample for non-uniform outer moduli (Proposition 4.2(iii)) -/

/-- Outer moduli `(2, 3)` for the counterexample showing that the literal $q_{\min}$ bound in
Proposition 4.2(iii) fails when $q_{\min} < q_{\max}$. -/
def concatCounterexampleOuterModuli : Fin 2 → ℕ := ![2, 3]

theorem concatCounterexampleOuterModuli_def :
    concatCounterexampleOuterModuli = ![2, 3] := by rfl

/-- Inner moduli `(3, 5)` for the counterexample showing that the literal $q_{\min}$ bound in
Proposition 4.2(iii) fails when $q_{\min} < q_{\max}$. -/
def concatCounterexampleInnerModuli : Fin 2 → ℕ := ![3, 5]

theorem concatCounterexampleInnerModuli_def :
    concatCounterexampleInnerModuli = ![3, 5] := by rfl

private theorem eq_univ_of_gt_coordWeight_fin2 {q : Fin 2 → ℕ} (I : Finset (Fin 2))
    (hq : ∀ i, 1 ≤ q i) (h0 : q 0 < coordWeight q I) (h1 : q 1 < coordWeight q I) :
    I = Finset.univ := by
  have hmem0 : (0 : Fin 2) ∈ I := by
    by_contra h
    have := (coordWeight_mono hq (fun i hi ↦ by
      fin_cases i <;> first | exact (h hi).elim | exact Finset.mem_singleton_self 1)).trans_eq
      (coordWeight_singleton q 1)
    omega
  have hmem1 : (1 : Fin 2) ∈ I := by
    by_contra h
    have := (coordWeight_mono hq (fun i hi ↦ by
      fin_cases i <;> first | exact Finset.mem_singleton_self 0 | exact (h hi).elim)).trans_eq
      (coordWeight_singleton q 0)
    omega
  ext i; fin_cases i <;> simp [hmem0, hmem1]

private theorem cr_fin2_props {q : Fin 2 → ℕ} (K : ℕ)
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q))
    (hK : 2 ≤ K) (hKq : ∀ i, K ≤ q i) :
    (chineseRemainderCode q K).card = K ∧
      IsNondegenerate (chineseRemainderCode q K) ∧
      minDist q (chineseRemainderCode q K) = amplitude q := by
  have hamp : amplitude q = q 0 * q 1 := by rw [amplitude_def, Fin.prod_univ_two]
  have hKN : K ≤ amplitude q := by nlinarith [hq 0, hq 1, hKq 0]
  have hD : minDist q (chineseRemainderCode q K) = amplitude q := by
    rw [minDist_chineseRemainderCode hq hcop hK hKN]
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have huniv : (amplitude q : ℝ) / (K : ℝ) < (coordWeight q Finset.univ : ℝ) := by
      rw [coordWeight_univ, div_lt_iff₀ hKpos]
      exact_mod_cast (by nlinarith [hq 0, hq 1] : amplitude q < amplitude q * K)
    refine le_antisymm (Nat.sInf_le ⟨Finset.univ, huniv, coordWeight_univ q⟩)
      (le_csInf ⟨amplitude q, Finset.univ, huniv, coordWeight_univ q⟩ ?_)
    rintro w ⟨I, hIgt, rfl⟩; rw [div_lt_iff₀ hKpos] at hIgt
    have hlt : amplitude q < coordWeight q I * K := by exact_mod_cast hIgt
    rw [eq_univ_of_gt_coordWeight_fin2 I (fun i ↦ (by decide : 1 ≤ 2).trans (hq i))
      (by nlinarith [hKq 1]) (by nlinarith [hKq 0]), coordWeight_univ]
  have hq0 := hq 0; have hq1 := hq 1
  refine ⟨card_chineseRemainderCode hcop hKN,
    isNondegenerate_of_lt_minDist (fun i ↦ (by decide : 1 ≤ 2).trans (hq i))
      (by rw [card_chineseRemainderCode hcop hKN]; omega) (fun i ↦ ?_), hD⟩
  rw [hD, hamp]; fin_cases i <;> [change q 0 < q 0 * q 1; change q 1 < q 0 * q 1] <;> nlinarith

/-- When $q_{\min} < q_{\max}$, the literal inequality
$\log D \ge (\log D_{\mathrm{in}})(\log D_{\mathrm{out}} / \log q_{\min})$ fails for genuine
non-degenerate Chinese Remainder outer and inner codes with pairwise coprime prime moduli: for
$q_{\mathrm{out}} = (2, 3)$, $\mathcal{C}_{\mathrm{out}} = \mathrm{CR}(q_{\mathrm{out}}, 2)$
($q_{\min} = 2$, $q_{\max} = 3$, $D_{\mathrm{out}} = 6$) and $\ell_{\mathrm{in}} = (3, 5)$,
$\mathcal{C}_{\mathrm{in}} = \mathrm{CR}(\ell_{\mathrm{in}}, 3)$ ($D_{\mathrm{in}} = 15$), there
exists an injective encoding map $\phi : \mathrm{Fin}\ 3 \to \mathcal{C}_{\mathrm{in}}$ and, for
every injective map $\phi : \mathrm{Fin}\ q_{\max} \to \mathcal{C}_{\mathrm{in}}$, the concatenated
code has minimum distance $D = 15^2 = 225$, satisfying
$\log 225 = 2 \log 15 < (\log 15)(\log 6 / \log 2)$. -/
theorem concat_minDist_lt_qmin_bound_counterexample :
    let q_out := concatCounterexampleOuterModuli
    let C_out := chineseRemainderCode q_out 2
    let ℓ_in := concatCounterexampleInnerModuli
    let C_in := chineseRemainderCode ℓ_in 3
    (∀ i, 2 ≤ q_out i) ∧ Pairwise (Nat.Coprime on q_out) ∧ IsNondegenerate C_out ∧
      (∀ j, 2 ≤ ℓ_in j) ∧ Pairwise (Nat.Coprime on ℓ_in) ∧ IsNondegenerate C_in ∧
      minDist q_out C_out = 6 ∧ minDist ℓ_in C_in = 15 ∧
      (∃ φ : Fin 3 → C_in, Function.Injective φ) ∧
      ∀ (hq : ∀ i, 1 ≤ q_out i)
        (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q_out) → C_in),
        Function.Injective φ →
        minDist (concatModuli (Fin 2) ℓ_in) (concatCode hq C_in C_out φ) = 225 ∧
        Real.log (minDist (concatModuli (Fin 2) ℓ_in) (concatCode hq C_in C_out φ) : ℝ) <
          Real.log (minDist ℓ_in C_in : ℝ) *
            (Real.log (minDist q_out C_out : ℝ) /
              Real.log ((Finset.univ.inf' Finset.univ_nonempty q_out : ℕ) : ℝ)) := by
  dsimp only
  set q_out := concatCounterexampleOuterModuli; set C_out := chineseRemainderCode q_out 2
  set ℓ_in := concatCounterexampleInnerModuli; set C_in := chineseRemainderCode ℓ_in 3
  have hq : ∀ i : Fin 2, 2 ≤ q_out i := fun i ↦ by fin_cases i <;> decide
  have hcop_out : Pairwise (Nat.Coprime on q_out) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  have hℓ : ∀ j : Fin 2, 2 ≤ ℓ_in j := fun j ↦ by fin_cases j <;> decide
  have hcop_in : Pairwise (Nat.Coprime on ℓ_in) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  obtain ⟨hcard_out, hnondeg_out, hD_out⟩ :=
    cr_fin2_props 2 hq hcop_out (by decide) (fun i ↦ by fin_cases i <;> decide)
  obtain ⟨hcard_in, hnondeg_in, hD_in⟩ :=
    cr_fin2_props 3 hℓ hcop_in (by decide) (fun j ↦ by fin_cases j <;> decide)
  have hamp_in : amplitude ℓ_in = 15 := by rw [amplitude_def, Fin.prod_univ_two]; rfl
  rw [show amplitude q_out = 6 by rw [amplitude_def, Fin.prod_univ_two]; rfl] at hD_out
  rw [hamp_in] at hD_in
  have hℓ1 : ∀ j : Fin 2, 1 ≤ ℓ_in j := fun j ↦ (by decide : 1 ≤ 2).trans (hℓ j)
  have hqmax : Finset.univ.sup' Finset.univ_nonempty q_out = 3 := by decide
  have hqmin : Finset.univ.inf' Finset.univ_nonempty q_out = 2 := by decide
  obtain ⟨φ₀, hφ₀⟩ := exists_injective_concat_map C_in (by rw [hqmax, hcard_in])
  refine ⟨hq, hcop_out, hnondeg_out, hℓ, hcop_in, hnondeg_in, hD_out, hD_in,
    ⟨φ₀ ∘ Fin.cast hqmax.symm, hφ₀.comp (Fin.cast_injective _)⟩, fun hq1 φ hφ ↦ ?_⟩
  have hD_concat : minDist (concatModuli (Fin 2) ℓ_in) (concatCode hq1 C_in C_out φ) = 225 := by
    have hcard_concat : 2 ≤ (concatCode hq1 C_in C_out φ).card := by
      rw [card_concatCode hq1 C_in C_out φ hφ, hcard_out]
    obtain ⟨u, hu, v, hv, huv, hmin⟩ := exists_mem_minDist hcard_concat
    obtain ⟨a, ha, rfl⟩ := mem_concatCode.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_concatCode.mp hv
    have hab : a ≠ b := fun h ↦ huv (congrArg (concatWord hq1 φ) h)
    have hsupp : (support (a - b)).card = 2 := by
      have hge := minDist_le_weightedDist ha hb hab
      rw [hD_out, weightedDist_def, weight_def] at hge
      rw [eq_univ_of_gt_coordWeight_fin2 (support (a - b)) hq1
        (by change 2 < _; omega) (by change 3 < _; omega), Finset.card_univ, Fintype.card_fin]
    rw [← hmin]; apply le_antisymm
    · rw [weightedDist_concatWord, Fin.prod_univ_two]
      exact Nat.mul_le_mul ((weightedDist_le_amplitude hℓ1 _ _).trans_eq hamp_in)
        ((weightedDist_le_amplitude hℓ1 _ _).trans_eq hamp_in)
    · have hpow := minDist_pow_card_support_le_weightedDist_concatWord hq1 hℓ1 hφ a b
      rwa [hD_in, hsupp] at hpow
  refine ⟨hD_concat, ?_⟩
  rw [hD_concat, hD_in, hD_out, hqmin]; push_cast
  have h2_lt : (2 : ℝ) < Real.log 6 / Real.log 2 := by
    rw [lt_div_iff₀ (Real.log_pos (by norm_num)),
      show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by rw [Real.log_pow]; ring]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [show (225 : ℝ) = (15 : ℝ) ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat, mul_comm (2 : ℝ)]
  exact mul_lt_mul_of_pos_left h2_lt (Real.log_pos (by norm_num : (1 : ℝ) < 15))

/-! ### Proposition 4.2(iv): Locality preservation and non-vacuity witness -/

/-- **Proposition 4.2(iv)**: If the inner code `C_in` has locality `r_in`, then the concatenated
code `concatCode hq C_in C_out φ` has locality `r_in`. -/
theorem HasLocality.concatCode {ι_out ι_in : Type*} [Fintype ι_out] [Fintype ι_in]
    [DecidableEq ι_out] [DecidableEq ι_in] [Nonempty ι_out]
    {q : ι_out → ℕ} {ℓ : ι_in → ℕ}
    {hq : ∀ i, 1 ≤ q i} {C_in : Finset (CodeSpace ℓ)} {C_out : Finset (CodeSpace q)}
    {φ : Fin (Finset.univ.sup' Finset.univ_nonempty q) → C_in} {r_in : ℝ}
    (hr : HasLocality ℓ C_in r_in) :
    HasLocality (concatModuli ι_out ℓ) (concatCode hq C_in C_out φ) r_in := by
  rw [hasLocality_def] at hr ⊢
  refine ⟨hr.1, fun ⟨i, j⟩ ↦ ?_⟩
  rcases (hasCoordLocality_def ℓ C_in j r_in).mp (hr.2 j) with ⟨hr_pos, S, hS, hwt⟩
  rw [hasCoordLocality_def]
  refine ⟨hr_pos, S.map ⟨Prod.mk i, Prod.mk_right_injective i⟩, ?_, ?_⟩
  · rw [isHelperSet_iff_unique_recovery] at hS ⊢
    exact ⟨by simpa using hS.1, fun u hu v hv hagree ↦
      hS.2 _ (concatCode_slice_mem hu i) _ (concatCode_slice_mem hv i)
        (fun k hk ↦ hagree (i, k) (Finset.mem_map_of_mem _ hk))⟩
  · simpa [coordWeight_def] using hwt

/-- Non-vacuity witness for Proposition 4.2: the concrete non-degenerate Chinese Remainder pair
`C_out = chineseRemainderCode concatCounterexampleOuterModuli 2` and
`C_in = chineseRemainderCode concatCounterexampleInnerModuli 3` satisfies all hypotheses of
`HasLocality.concatCode` (with `r_in = 2`) and `minDist_concatCode_log_ge`. -/
theorem concatCode_nondegenerate_witness :
    let q_out := concatCounterexampleOuterModuli
    let C_out := chineseRemainderCode q_out 2
    let ℓ_in := concatCounterexampleInnerModuli
    let C_in := chineseRemainderCode ℓ_in 3
    IsNondegenerate C_out ∧ IsNondegenerate C_in ∧ HasLocality ℓ_in C_in 2 ∧
      ∃ (hq : ∀ i, 1 ≤ q_out i)
        (φ : Fin (Finset.univ.sup' Finset.univ_nonempty q_out) → C_in),
        Function.Injective φ ∧
        HasLocality (concatModuli (Fin 2) ℓ_in) (concatCode hq C_in C_out φ) 2 ∧
        Real.log (minDist ℓ_in C_in : ℝ) *
            (Real.log (minDist q_out C_out : ℝ) /
              Real.log ((Finset.univ.sup' Finset.univ_nonempty q_out : ℕ) : ℝ)) ≤
          Real.log (minDist (concatModuli (Fin 2) ℓ_in) (concatCode hq C_in C_out φ) : ℝ) := by
  dsimp only
  set q_out := concatCounterexampleOuterModuli; set C_out := chineseRemainderCode q_out 2
  set ℓ_in := concatCounterexampleInnerModuli; set C_in := chineseRemainderCode ℓ_in 3
  obtain ⟨hq, hcop_out, hnondeg_out, hℓ, hcop_in, hnondeg_in, _, _, ⟨φ₀, hφ₀⟩, _⟩ :=
    concat_minDist_lt_qmin_bound_counterexample
  have hr_in : HasLocality ℓ_in C_in 2 := by
    rw [hasLocality_def]; refine ⟨by norm_num, fun j ↦ ?_⟩; rw [hasCoordLocality_def]
    refine ⟨by norm_num, {1 - j}, (isHelperSet_chineseRemainderCode_iff hℓ hcop_in).mpr
      ⟨by revert j; decide, by rw [coordWeight_singleton]; revert j; decide⟩, ?_⟩
    rw [coordWeight_singleton]
    fin_cases j
    · change ((5 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) ^ (2 : ℝ); norm_num
    · change ((3 : ℕ) : ℝ) ≤ ((5 : ℕ) : ℝ) ^ (2 : ℝ); norm_num
  have hC_out2 : 2 ≤ C_out.card := by
    rw [card_chineseRemainderCode hcop_out (by rw [amplitude_def, Fin.prod_univ_two]; decide)]
  exact ⟨hnondeg_out, hnondeg_in, hr_in, fun i ↦ (by decide : 1 ≤ 2).trans (hq i),
    φ₀ ∘ Fin.cast (by decide : 3 = Finset.univ.sup' Finset.univ_nonempty q_out),
    hφ₀.comp (Fin.cast_injective _), hr_in.concatCode,
    minDist_concatCode_log_ge hq hℓ hC_out2 (hφ₀.comp (Fin.cast_injective _))⟩

end Papers.arxiv_2604_26756
