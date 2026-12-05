module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Papers.arxiv_2610_26146.RecursiveCarry

/-!
# Lacunary Spectral Extension over Binary Trees

Single-stage and recursive binary-tree spectral extension over prefix-closed increasing digit-word
sequences, $q$-lacunarity of added frequencies, and injectivity across infinite binary encodings
under standard Lean axioms:

1. **Binary encodings and stage state**: `BinWord`, `BinSeq`, `binPrefix`, `binParent`, `binLast`,
   `SpectralStageData`, and `initSpectralStageData` tracking stage-$k$ frequencies
   $\lambda_k(W, \iota)$, global maximum $M_k$, and strictly $q$-separated additional values.
2. **Single-stage and recursive spectral extension**: `spectralStageStep` and
   `recursive_spectral_extension` constructing binary-indexed frequency families
   $\Lambda(I) = \Lambda(\mathcal{J}) \cup E(I)$ such that $t \Lambda(I)$ is a spectrum of
   $\mu_{q,D}$ for every multiplier $t \in \mathcal{T}$, $E(I)$ is a $q$-lacunary set of positive
   integers disjoint from $\Lambda(\mathcal{J})$, and $\Lambda(I) \ne \Lambda(I')$ for $I \ne I'$
   (Theorem 3.4).

## Main declarations

* `Papers.«arxiv-2610.26146».BinWord`, `Papers.«arxiv-2610.26146».BinSeq`,
  `Papers.«arxiv-2610.26146».binPrefix`, `Papers.«arxiv-2610.26146».binParent`,
  `Papers.«arxiv-2610.26146».binLast`, `Papers.«arxiv-2610.26146».SpectralStageData`,
  `Papers.«arxiv-2610.26146».initSpectralStageData`, `Papers.«arxiv-2610.26146».spectralStageStep`,
  `Papers.«arxiv-2610.26146».recursive_spectral_extension`.

## Source correspondence

* `Beurling-density-260921.tex` (`arXiv:2610.26146`):
  * Section 3, Theorem 3.4 (`\label{thm3.4}`, lines 672–1004): all declarations in this module.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal Pointwise

namespace Papers.arxiv_2610_26146

/-! ### 1. Binary Encodings and Prefix Operations -/

/-- Finite binary encoding $\iota = \iota_1 \cdots \iota_k \in \{0, 1\}^k$. -/
abbrev BinWord (k : ℕ) := Fin k → Fin 2

/-- Infinite binary encoding $I = i_1 i_2 \cdots \in \{0, 1\}^{\mathbb{N}}$. -/
abbrev BinSeq := ℕ → Fin 2

/-- Length-$k$ prefix $I|_k$ of an infinite binary encoding $I$. -/
def binPrefix (k : ℕ) (I : BinSeq) : BinWord k :=
  fun j ↦ I j.1

/-- Parent prefix $\iota^- = \iota_1 \cdots \iota_k$ of $\iota \in \{0, 1\}^{k+1}$. -/
def binParent {k : ℕ} (ι : BinWord (k + 1)) : BinWord k :=
  fun j ↦ ι ⟨j.1, Nat.lt_succ_of_lt j.2⟩

/-- Final symbol $\iota_{k+1}$ of $\iota \in \{0, 1\}^{k+1}$. -/
def binLast {k : ℕ} (ι : BinWord (k + 1)) : Fin 2 :=
  ι (Fin.last k)

@[simp]
lemma binParent_binPrefix (k : ℕ) (I : BinSeq) :
    binParent (binPrefix (k + 1) I) = binPrefix k I := rfl

@[simp]
lemma binLast_binPrefix (k : ℕ) (I : BinSeq) :
    binLast (binPrefix (k + 1) I) = I k := rfl

/-- Distinct infinite binary sequences differ at some first coordinate $k \in \mathbb{N}$. -/
theorem exists_first_diff_of_ne_binSeq {I I' : BinSeq} (hne : I ≠ I') :
    ∃ k : ℕ, binPrefix k I = binPrefix k I' ∧ I k ≠ I' k := by
  classical
  have hex : ∃ n : ℕ, I n ≠ I' n := Function.ne_iff.mp hne
  let k : ℕ := Nat.find hex
  refine ⟨k, ?_, Nat.find_spec hex⟩
  funext j
  by_contra hne_j
  exact Nat.find_min hex j.2 hne_j

/-! ### 2. Stage State and Successive Exponent Assignment -/

/-- Stage-$k$ state of the recursive spectral extension across all binary prefixes $\iota \in
\{0, 1\}^k$, recording scale $m_k$, integer frequencies $\lambda_k(W, \iota)$, global maximum
$M_k$, and all additional frequencies assigned through stage $k$ in assignment order. -/
structure SpectralStageData (q m k : ℕ) where
  /-- Word length $m_k$ at stage $k$. -/
  len : ℕ
  /-- Integer frequency table $\lambda_k(W, \iota) \in \mathbb{Z}$ for $\iota \in \{0, 1\}^k$ and
  $W \in \Omega^{m_k}$. -/
  freq : BinWord k → DigitWord m len → ℤ
  /-- Global maximum $M_k = \max_{\iota, W} \lambda_k(W, \iota)$. -/
  maxFreq : ℕ
  /-- Every frequency at stage $k$ is nonnegative. -/
  freq_nonneg : ∀ ι W, 0 ≤ freq ι W
  /-- Every frequency at stage $k$ is bounded above by $M_k$. -/
  freq_le_max : ∀ ι W, freq ι W ≤ (maxFreq : ℤ)
  /-- List of all additional frequencies assigned across stages $1, \dots, k$, in order. -/
  extraList : List ℤ
  /-- Every additional frequency in `extraList` is at least $2$. -/
  extra_ge_two : ∀ x ∈ extraList, (2 : ℤ) ≤ x
  /-- Every additional frequency in `extraList` is bounded by $M_k$. -/
  extra_le_max : ∀ x ∈ extraList, x ≤ (maxFreq : ℤ)
  /-- `extraList` is strictly $q$-separated: `q * extraList[i] < extraList[j]` for `i < j`. -/
  extra_q_sep : ∀ (i j : Fin extraList.length), i < j →
    (q : ℤ) * extraList[i] < extraList[j]

/-- Initial stage-$0$ spectral state with $m_0 = 0$, $\lambda_0(\emptyset, \emptyset) = 0$,
$M_0 = 0$, and empty additional list. -/
def initSpectralStageData (q m : ℕ) : SpectralStageData q m 0 where
  len := 0
  freq _ _ := 0
  maxFreq := 0
  freq_nonneg _ _ := le_rfl
  freq_le_max _ _ := le_rfl
  extraList := []
  extra_ge_two _ h := by simp at h
  extra_le_max _ h := by simp at h
  extra_q_sep i _ _ := Fin.elim0 i

private noncomputable def recAssignTable {N : ℕ} (q m_next b : ℕ) (baseFreq : Fin N → ℤ)
    (initBound : ℤ) (P : Fin N → ℕ → Prop)
    (hex : ∀ (i : Fin N) (B : ℤ), ∃ r : ℕ, P i r ∧
      B < baseFreq i + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ))) :
    ℕ → ℤ × (Fin N → ℤ)
  | 0 => (initBound, fun _ ↦ 0)
  | j + 1 =>
    let s' := recAssignTable q m_next b baseFreq initBound P hex j
    if hj : j < N then
      let idx : Fin N := ⟨j, hj⟩
      let target : ℤ := max ((q : ℤ) * s'.1) initBound
      let r : ℕ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex idx target)
      let val : ℤ := baseFreq idx + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ))
      (val, Function.update s'.2 idx val)
    else s'

private lemma recAssignTable_spec {N : ℕ} (q m_next b : ℕ) (hq2 : 2 ≤ q) (baseFreq : Fin N → ℤ)
    (initBound : ℤ) (hinit1 : (1 : ℤ) ≤ initBound)
    (P : Fin N → ℕ → Prop)
    (hex : ∀ (i : Fin N) (B : ℤ), ∃ r : ℕ, P i r ∧
      B < baseFreq i + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ)))
    (j : ℕ) (hjN : j ≤ N) :
    let s := recAssignTable q m_next b baseFreq initBound P hex j
    initBound ≤ s.1 ∧
    (∀ (i : Fin N), i.1 < j → (2 : ℤ) ≤ s.2 i ∧ s.2 i ≤ s.1) ∧
    (∀ (i₁ i₂ : Fin N), i₁ < i₂ → i₂.1 < j → (q : ℤ) * s.2 i₁ < s.2 i₂) ∧
    (∀ (i : Fin N), i.1 < j →
      ∃ r : ℕ, P i r ∧ s.2 i = baseFreq i + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ))) := by
  induction j with
  | zero =>
    refine ⟨le_rfl, fun i hi ↦ (Nat.not_lt_zero _ hi).elim,
      fun _ i₂ _ hi₂ ↦ (Nat.not_lt_zero _ hi₂).elim,
      fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ j ih =>
    have hj : j < N := Nat.lt_of_succ_le hjN
    obtain ⟨hmax_prev, hmem_prev, hsep_prev, hform_prev⟩ := ih hj.le
    dsimp only [recAssignTable]
    rw [dite_eq_left hj]
    dsimp only
    set s' := recAssignTable q m_next b baseFreq initBound P hex j
    let idx : Fin N := ⟨j, hj⟩
    let target : ℤ := max ((q : ℤ) * s'.1) initBound
    let r : ℕ := @Nat.find _ (fun _ ↦ Classical.propDecidable _) (hex idx target)
    have hr := @Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (hex idx target)
    let val : ℤ := baseFreq idx + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ))
    have hval_gt : target < val := hr.2
    have hinit_gt : initBound < val := (le_max_right _ _).trans_lt hval_gt
    have hqmax_gt : (q : ℤ) * s'.1 < val := (le_max_left _ _).trans_lt hval_gt
    have hs'_le_val : s'.1 ≤ val := by
      have h1 : s'.1 ≤ (q : ℤ) * s'.1 :=
        le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
    refine ⟨hinit_gt.le, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hij : i = idx
      · subst hij
        rw [Function.update_self]
        exact ⟨by linarith, le_rfl⟩
      · have hilt : i.1 < j := by
          have : i.1 ≠ j := fun h' ↦ hij (Fin.ext h')
          omega
        rw [Function.update_of_ne hij]
        exact ⟨(hmem_prev i hilt).1, (hmem_prev i hilt).2.trans hs'_le_val⟩
    · intro i₁ i₂ h12 hi₂
      by_cases hi₂_eq : i₂ = idx
      · subst hi₂_eq
        have hi₁_ne : i₁ ≠ idx := Fin.ne_of_lt h12
        rw [Function.update_self, Function.update_of_ne hi₁_ne]
        have hle1 : (q : ℤ) * s'.2 i₁ ≤ (q : ℤ) * s'.1 :=
          mul_le_mul_of_nonneg_left (hmem_prev i₁ h12).2 (by omega)
        exact hle1.trans_lt hqmax_gt
      · have hi₂_lt : i₂.1 < j := by
          have : i₂.1 ≠ j := fun h' ↦ hi₂_eq (Fin.ext h')
          omega
        have hi₁_ne : i₁ ≠ idx := fun h' ↦ by
          subst h'; exact (Fin.lt_def.mp h12).not_ge hi₂_lt.le
        rw [Function.update_of_ne hi₁_ne, Function.update_of_ne hi₂_eq]
        exact hsep_prev i₁ i₂ h12 hi₂_lt
    · intro i hi
      by_cases hij : i = idx
      · subst hij
        rw [Function.update_self]
        exact ⟨r, hr.1, rfl⟩
      · have hilt : i.1 < j := by
          have : i.1 ≠ j := fun h' ↦ hij (Fin.ext h')
          omega
        rw [Function.update_of_ne hij]
        exact hform_prev i hilt

private lemma recAssignTable_zero_gt {N : ℕ} (q m_next b : ℕ) (baseFreq : Fin N → ℤ)
    (initBound : ℤ) (P : Fin N → ℕ → Prop)
    (hex : ∀ (i : Fin N) (B : ℤ), ∃ r : ℕ, P i r ∧
      B < baseFreq i + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (b : ℤ)))
    (hN : 0 < N) :
    (q : ℤ) * initBound < (recAssignTable q m_next b baseFreq initBound P hex N).2 ⟨0, hN⟩ := by
  have hfreeze : ∀ d : ℕ, 1 + d ≤ N →
      (recAssignTable q m_next b baseFreq initBound P hex (1 + d)).2 ⟨0, hN⟩ =
        (recAssignTable q m_next b baseFreq initBound P hex 1).2 ⟨0, hN⟩ := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      rw [Nat.add_succ]
      dsimp only [recAssignTable]
      rw [dite_eq_left (by omega : 1 + d < N)]
      dsimp only
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.lt_def.mpr (show 0 < 1 + d by omega)))]
      exact ih (by omega)
  have hN1 : N = 1 + (N - 1) := by omega
  have hfr := hfreeze (N - 1) (by omega)
  rw [← hN1] at hfr
  rw [hfr]
  dsimp only [recAssignTable]
  rw [dite_eq_left hN]
  dsimp only
  rw [Function.update_self]
  exact (le_max_left _ _).trans_lt
    (@Nat.find_spec _ (fun _ ↦ Classical.propDecidable _) (hex ⟨0, hN⟩ _)).2

private def distinguishedWord (m n : ℕ) [NeZero m] (hm2 : 2 ≤ m) : DigitWord m (n + 1) :=
  fun i ↦ if i.1 = n then ⟨1, by omega⟩ else 0

private lemma distinguishedWord_notMem_zeroPad {m γ len : ℕ} [NeZero m] (hm2 : 2 ≤ m)
    (hγ : γ < len) {Jγ : Set (DigitWord m γ)} {Jlen : Set (DigitWord m len)}
    (hpad : ∀ W : DigitWord m len, W ∈ Jlen ↔
      prefixWord hγ.le W ∈ Jγ ∧ suffixWord hγ.le W = zeroWord m (len - γ)) :
    let hlen : len = (len - 1) + 1 := by omega
    (fun i : Fin len ↦ distinguishedWord m (len - 1) hm2 (Fin.cast hlen i)) ∉ Jlen := by
  intro hlen hmem
  have hsuff := ((hpad _).mp hmem).2
  let idx : Fin (len - γ) := ⟨(len - 1) - γ, by omega⟩
  have h0 : (suffixWord hγ.le
      (fun i : Fin len ↦ distinguishedWord m (len - 1) hm2 (Fin.cast hlen i)) idx : ℕ) =
      (zeroWord m (len - γ) idx : ℕ) :=
    congrArg (fun x : Fin m ↦ (x : ℕ)) (congrFun hsuff idx)
  change (distinguishedWord m (len - 1) hm2
    (Fin.cast hlen ⟨γ + ((len - 1) - γ), _⟩) : ℕ) = (zeroWord m (len - γ) idx : ℕ) at h0
  dsimp only [distinguishedWord, Fin.cast] at h0
  rw [zeroWord_apply] at h0
  have heq_idx : γ + (len - 1 - γ) = len - 1 := by omega
  simp [heq_idx] at h0

/-! ### 3. Single-Stage Spectral Extension Step -/

/-- **Single-stage spectral extension step** (Step 1–Step 5 of Theorem 3.4 at stage $k + 1$):
constructs stage-$(k+1)$ integer carries $c_{k+1}(P, J, \iota)$ and updated `SpectralStageData`,
preserving core word evaluations, decomposing $\Lambda_{k+1}(\iota)$, establishing the uniform
tail Fourier lower bound $\ge \varepsilon_t^4$, and separating binary children at the distinguished
node $0^{m_{k+1}-1} 1$. -/
theorem spectralStageStep {q m : ℕ} {D : Finset ℤ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) (hD : D.Nonempty)
    {t : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1) (hδ : 0 < δ) {η : ℝ → Fin 2 → ℕ}
    (hη : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), ∀ (j : Fin 2) (y : ℝ), |y| < δ →
      ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (x + (t : ℝ) * (η x j : ℝ) + y)‖)
    (hη0 : ∀ x ∈ Set.Icc (0 : ℝ) (t : ℝ), x ≤ δ → η x 0 = 0)
    (hb_pos : 0 < η 0 1)
    (k : ℕ) (st : SpectralStageData q m k)
    {γ m_next : ℕ} (hm_lt_γ : st.len < γ) (hγ_lt_m : γ < m_next)
    (Jprev : Set (DigitWord m st.len))
    (Jγ : Set (DigitWord m γ)) (Jnext : Set (DigitWord m m_next))
    (hJ_core : ∀ ι (P : DigitWord m st.len), P ∈ Jprev → st.freq ι P = (wordEval q l P : ℤ))
    (hJ_pref : ∀ W ∈ Jnext, prefixWord (by omega : st.len ≤ m_next) W ∈ Jprev)
    (hJ_pad : ∀ W : DigitWord m m_next,
      let _ := hl.neZero_m
      W ∈ Jnext ↔ prefixWord hγ_lt_m.le W ∈ Jγ ∧ suffixWord hγ_lt_m.le W = zeroWord m (m_next - γ))
    (hsmall_gap : (t : ℝ) * (q : ℝ) ^ ((γ : ℤ) - (m_next : ℤ)) < δ / 4)
    (hsmall_prev : (t : ℝ) * (q : ℝ) ^ (-(m_next : ℤ)) * (st.maxFreq : ℝ) < δ / 4) :
    let _ := hl.neZero_m
    let n_next := m_next - st.len
    ∃ (c_next : BinWord (k + 1) → DigitWord m st.len → DigitWord m n_next → ℤ)
      (st_next : SpectralStageData q m (k + 1))
      (hlen_eq : st_next.len = m_next),
      (∃ L : List ℤ, st_next.extraList = st.extraList ++ L) ∧
      (∀ ι P, c_next ι P (zeroWord m n_next) = 0) ∧
      (∀ ι W, W ∈ Jnext →
        c_next ι (prefixWord (by omega : st.len ≤ m_next) W)
          (suffixWord (by omega : st.len ≤ m_next) W) = 0) ∧
      (∀ ι (W : DigitWord m m_next), st_next.freq ι (hlen_eq.symm ▸ W) =
        st.freq (binParent ι) (prefixWord (by omega : st.len ≤ m_next) W) +
          (q : ℤ) ^ st.len *
            (wordEval q l (suffixWord (by omega : st.len ≤ m_next) W) : ℤ) +
          (q : ℤ) ^ m_next *
            c_next ι (prefixWord (by omega : st.len ≤ m_next) W)
              (suffixWord (by omega : st.len ≤ m_next) W)) ∧
      (∀ ι : BinWord (k + 1), ∀ W : DigitWord m m_next,
        ε ^ 4 ≤ ‖fourierTransform (selfSimilarMeasure q D)
          ((t : ℝ) * (st_next.freq ι (hlen_eq.symm ▸ W) : ℝ) / (q : ℝ) ^ m_next)‖ ^ 2) ∧
      (∃ (extraOf : BinWord (k + 1) → Finset ℤ),
        (∀ ι, (extraOf ι : Set ℤ) ⊆ {x : ℤ | x ∈ st_next.extraList}) ∧
        (∀ ι x, x ∈ extraOf ι → x ∉ st.extraList) ∧
        (∀ ι x, x ∈ extraOf ι → (q : ℤ) ^ m_next ≤ x) ∧
        (∀ ι, Set.range (fun W : DigitWord m m_next ↦
            (st_next.freq ι (hlen_eq.symm ▸ W) : ℝ)) =
          Set.range (fun P : DigitWord m st.len ↦ (st.freq (binParent ι) P : ℝ)) ∪
          (((↑) : ℕ → ℝ) '' (wordEval q l '' Jnext)) ∪
          (((↑) : ℤ → ℝ) '' (extraOf ι : Set ℤ))) ∧
        (∀ ι₁ ι₂, ι₁ ≠ ι₂ → Disjoint (extraOf ι₁) (extraOf ι₂)) ∧
        (∀ ι₁ ι₂, binLast ι₁ ≠ binLast ι₂ →
          ∃ lam : ℤ, lam ∈ extraOf ι₁ ∧ lam ∉ extraOf ι₂)) := by
  classical
  let _ := hl.neZero_m
  have hq2 : 2 ≤ q := hl.two_le_q
  have hm2 : 2 ≤ m := hl.1
  let n_next : ℕ := m_next - st.len
  have hlen_le : st.len ≤ m_next := by omega
  let Triple := BinWord (k + 1) × DigitWord m st.len × DigitWord m n_next
  let isNew : Triple → Prop := fun tr ↦
    tr.2.2 ≠ zeroWord m n_next ∧ combineSplitWord hlen_le tr.2.1 tr.2.2 ∉ Jnext
  let newFinset : Finset Triple := Finset.univ.filter isNew
  let N : ℕ := newFinset.card
  let rankEquiv : newFinset ≃ Fin N := Fintype.equivFinOfCardEq (Fintype.card_coe newFinset)
  let idxToTriple : Fin N → newFinset := rankEquiv.symm
  let xVal : DigitWord m n_next → ℝ :=
    fun J ↦ (t : ℝ) * (wordEval q l J : ℝ) / (q : ℝ) ^ n_next
  let yVal : BinWord (k + 1) → DigitWord m st.len → ℝ :=
    fun ι P ↦ (t : ℝ) * (st.freq (binParent ι) P : ℝ) / (q : ℝ) ^ m_next
  have hn_pos : 1 ≤ n_next := by omega
  let distJ : DigitWord m n_next :=
    fun i ↦ distinguishedWord m (n_next - 1) hm2 (Fin.cast (by omega) i)
  let σChoice : Triple → Fin 2 := fun tr ↦
    if tr.2.1 = zeroWord m st.len ∧ tr.2.2 = distJ then binLast tr.1 else 0
  let baseFreq : Triple → ℤ := fun tr ↦
    st.freq (binParent tr.1) tr.2.1 +
      (q : ℤ) ^ st.len * (wordEval q l tr.2.2 : ℤ) +
      (q : ℤ) ^ m_next * (η (xVal tr.2.2) (σChoice tr) : ℤ)
  let zVal : Triple → ℝ := fun tr ↦
    xVal tr.2.2 + yVal tr.1 tr.2.1 + (t : ℝ) * (η (xVal tr.2.2) (σChoice tr) : ℝ)
  let condProp : Fin N → ℕ → Prop := fun idx r ↦
    1 ≤ r ∧ |zVal (idxToTriple idx).1| / (q : ℝ) ^ r < δ
  have hex_exp : ∀ (idx : Fin N) (B : ℤ), ∃ r : ℕ, condProp idx r ∧
      B < baseFreq (idxToTriple idx).1 + (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (η 0 1 : ℤ)) := by
    intro idx B
    let tr : Triple := (idxToTriple idx).1
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hq_gt1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
    have htend0 : Tendsto (fun r : ℕ ↦ |zVal tr| / (q : ℝ) ^ r) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv, ← inv_pow]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le)
        (inv_lt_one_of_one_lt₀ hq_gt1)).const_mul |zVal tr|
    obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp (htend0.eventually (gt_mem_nhds hδ))
    have hbase_nn : 0 ≤ baseFreq tr := by
      have h1 := st.freq_nonneg (binParent tr.1) tr.2.1; positivity
    let r₂ : ℕ := Int.toNat (max B 0) + 1
    let r : ℕ := max 1 (max r₁ r₂)
    refine ⟨r, ⟨le_max_left _ _, ?_⟩, ?_⟩
    · have hr₁_le : r₁ ≤ r := (le_max_left _ _).trans (le_max_right _ _)
      exact (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hq_pos r₁)
        (pow_le_pow_right₀ hq_gt1.le hr₁_le)).trans_lt (hr₁ r₁ le_rfl)
    · have hr₂_le : r₂ ≤ r := (le_max_right _ _).trans (le_max_right _ _)
      have hr_gt : (r₂ : ℤ) ≤ (q : ℤ) ^ r := by
        have h1 : r₂ ≤ q ^ r := (Nat.lt_pow_self (by omega : 1 < q)).le.trans
          (Nat.pow_le_pow_right (by omega) hr₂_le)
        exact_mod_cast h1
      have hqm_pos : (1 : ℤ) ≤ (q : ℤ) ^ m_next := by
        exact_mod_cast Nat.one_le_pow m_next q (by omega)
      have hb1 : (1 : ℤ) ≤ (η 0 1 : ℤ) := by exact_mod_cast hb_pos
      have hprod1 : (q : ℤ) ^ r ≤ (q : ℤ) ^ r * (η 0 1 : ℤ) :=
        le_mul_of_one_le_right (pow_nonneg (by omega) r) hb1
      have hprod2 : (q : ℤ) ^ r * (η 0 1 : ℤ) ≤ (q : ℤ) ^ m_next * ((q : ℤ) ^ r * (η 0 1 : ℤ)) :=
        le_mul_of_one_le_left (by positivity) hqm_pos
      have hB_lt : B < (r₂ : ℤ) := by dsimp [r₂]; omega
      linarith
  let initBound : ℤ := max ((q : ℤ) * (st.maxFreq : ℤ)) 1
  have hinit1 : (1 : ℤ) ≤ initBound := le_max_right _ _
  have hinit_ge : ∀ x ∈ st.extraList, x ≤ initBound := fun x hx ↦ by
    have h1 := st.extra_le_max x hx
    have hq_ge : (st.maxFreq : ℤ) ≤ (q : ℤ) * (st.maxFreq : ℤ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ q))
    exact le_max_of_le_left (h1.trans hq_ge)
  let baseIdx : Fin N → ℤ := fun idx ↦ baseFreq (idxToTriple idx).1
  let finalState := recAssignTable q m_next (η 0 1) baseIdx initBound condProp hex_exp N
  obtain ⟨_, hfinal_mem, hfinal_sep, hfinal_form⟩ :=
    recAssignTable_spec q m_next (η 0 1) hq2 baseIdx initBound hinit1 condProp hex_exp N le_rfl
  have hfinal_inj : Function.Injective finalState.2 := fun i₁ i₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hsep := hfinal_sep i₁ i₂ hlt i₂.2
      have hpos : (0 : ℤ) < finalState.2 i₁ := by linarith [(hfinal_mem i₁ i₁.2).1]
      have hmul : finalState.2 i₁ ≤ (q : ℤ) * finalState.2 i₁ :=
        le_mul_of_one_le_left hpos.le (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
    · have hsep := hfinal_sep i₂ i₁ hgt i₁.2
      have hpos : (0 : ℤ) < finalState.2 i₂ := by linarith [(hfinal_mem i₂ i₂.2).1]
      have hmul : finalState.2 i₂ ≤ (q : ℤ) * finalState.2 i₂ :=
        le_mul_of_one_le_left hpos.le (by exact_mod_cast (by omega : 1 ≤ q))
      linarith
  let rChoice : newFinset → ℕ :=
    fun u ↦ Classical.choose (hfinal_form (rankEquiv u) (rankEquiv u).2)
  have hrChoice : ∀ u : newFinset,
      1 ≤ rChoice u ∧ |zVal u.1| / (q : ℝ) ^ rChoice u < δ ∧
      finalState.2 (rankEquiv u) = baseFreq u.1 +
        (q : ℤ) ^ m_next * ((q : ℤ) ^ rChoice u * (η 0 1 : ℤ)) := fun u ↦ by
    have hc := Classical.choose_spec (hfinal_form (rankEquiv u) (rankEquiv u).2)
    have hidx : idxToTriple (rankEquiv u) = u := rankEquiv.symm_apply_apply u
    have hc1 : condProp (rankEquiv u) (rChoice u) := hc.1
    have hc2 : finalState.2 (rankEquiv u) =
        baseFreq (idxToTriple (rankEquiv u)).1 +
          (q : ℤ) ^ m_next * ((q : ℤ) ^ rChoice u * (η 0 1 : ℤ)) := hc.2
    dsimp [condProp] at hc1
    rw [hidx] at hc1 hc2
    exact ⟨hc1.1, hc1.2, hc2⟩
  let c_next : BinWord (k + 1) → DigitWord m st.len → DigitWord m n_next → ℤ :=
    fun ι P J ↦
      if h : isNew (ι, P, J) then
        let u : newFinset := ⟨(ι, P, J), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        (η (xVal J) (σChoice (ι, P, J)) : ℤ) + (q : ℤ) ^ rChoice u * (η 0 1 : ℤ)
      else 0
  have hc_zero : ∀ ι P, c_next ι P (zeroWord m n_next) = 0 := fun ι P ↦ by
    dsimp [c_next]; split_ifs with h
    · exact (h.1 rfl).elim
    · rfl
  have hc_core : ∀ ι W, W ∈ Jnext →
      c_next ι (prefixWord hlen_le W) (suffixWord hlen_le W) = 0 := fun ι W hW ↦ by
    dsimp [c_next]; split_ifs with h
    · have h2 := h.2
      rw [combineSplitWord_prefix_suffix] at h2
      exact (h2 hW).elim
    · rfl
  let freqNext : BinWord (k + 1) → DigitWord m m_next → ℤ := fun ι W ↦
    st.freq (binParent ι) (prefixWord hlen_le W) +
      (q : ℤ) ^ st.len * (wordEval q l (suffixWord hlen_le W) : ℤ) +
      (q : ℤ) ^ m_next * c_next ι (prefixWord hlen_le W) (suffixWord hlen_le W)
  have hfreqNext_new : ∀ u : newFinset,
      freqNext u.1.1 (combineSplitWord hlen_le u.1.2.1 u.1.2.2) =
        finalState.2 (rankEquiv u) := fun u ↦ by
    have hu_new : isNew u.1 := (Finset.mem_filter.mp u.2).2
    dsimp [freqNext, c_next]
    rw [prefixWord_combineSplitWord, suffixWord_combineSplitWord]
    split_ifs with h
    · rw [(hrChoice u).2.2]; dsimp [baseFreq]; ring
    · exact (h hu_new).elim
  let newList : List ℤ := List.ofFn finalState.2
  let extraListNext : List ℤ := st.extraList ++ newList
  have hextra_ge2 : ∀ x ∈ extraListNext, (2 : ℤ) ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact st.extra_ge_two x hx1
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx2
      exact (hfinal_mem i i.2).1
  have hextra_q_sep : ∀ (i j : Fin extraListNext.length), i < j →
      (q : ℤ) * extraListNext[i] < extraListNext[j] := by
    intro i j hij
    have hlen_app : extraListNext.length = st.extraList.length + newList.length :=
      List.length_append
    by_cases hi : i.1 < st.extraList.length
    · by_cases hj : j.1 < st.extraList.length
      · simp only [extraListNext, Fin.getElem_fin]
        rw [List.getElem_append_left hi, List.getElem_append_left hj]
        have hsep := st.extra_q_sep ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij
        simpa only [Fin.getElem_fin] using hsep
      · have hj_sub : j.1 - st.extraList.length < newList.length := by omega
        have hj_fin : j.1 - st.extraList.length < N := by simpa [newList] using hj_sub
        simp only [extraListNext, Fin.getElem_fin]
        rw [List.getElem_append_left hi, List.getElem_append_right (Nat.not_lt.mp hj)]
        simp only [newList, List.getElem_ofFn]
        have hle_init : st.extraList[i.1] ≤ initBound :=
          hinit_ge _ (List.getElem_mem _)
        have hq_le : (q : ℤ) * st.extraList[i.1] ≤ (q : ℤ) * initBound :=
          mul_le_mul_of_nonneg_left hle_init (by omega)
        have hq_init_lt :
            (q : ℤ) * initBound < finalState.2 ⟨j.1 - st.extraList.length, hj_fin⟩ := by
          have h0_gt :=
            recAssignTable_zero_gt q m_next (η 0 1) baseIdx initBound condProp hex_exp (by omega)
          rcases Nat.eq_zero_or_pos (j.1 - st.extraList.length) with h0 | hpos
          · have : (⟨j.1 - st.extraList.length, hj_fin⟩ : Fin N) = ⟨0, by omega⟩ := Fin.ext h0
            rwa [this]
          · have hsep0 := hfinal_sep ⟨0, by omega⟩ ⟨j.1 - st.extraList.length, hj_fin⟩ hpos hj_fin
            have h0_ge2 := (hfinal_mem ⟨0, by omega⟩ (by omega)).1
            have hle0 : finalState.2 ⟨0, by omega⟩ ≤ (q : ℤ) * finalState.2 ⟨0, by omega⟩ :=
              le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ q))
            linarith
        exact hq_le.trans_lt hq_init_lt
    · have hij_lt : i.1 < j.1 := Fin.lt_def.mp hij
      have hj_not : ¬ j.1 < st.extraList.length := by omega
      have hi_sub : i.1 - st.extraList.length < newList.length := by omega
      have hj_sub : j.1 - st.extraList.length < newList.length := by omega
      have hi_fin : i.1 - st.extraList.length < N := by simpa [newList] using hi_sub
      have hj_fin : j.1 - st.extraList.length < N := by simpa [newList] using hj_sub
      simp only [extraListNext, Fin.getElem_fin]
      rw [List.getElem_append_right (Nat.not_lt.mp hi),
        List.getElem_append_right (Nat.not_lt.mp hj_not)]
      simp only [newList, List.getElem_ofFn]
      exact hfinal_sep ⟨i.1 - st.extraList.length, hi_fin⟩ ⟨j.1 - st.extraList.length, hj_fin⟩
        (Fin.lt_def.mpr (show i.1 - st.extraList.length < j.1 - st.extraList.length by omega))
        hj_fin
  let maxNext : ℕ := max (Int.toNat finalState.1) (st.maxFreq + q ^ m_next)
  have hfreq_nonneg : ∀ ι W, 0 ≤ freqNext ι W := fun ι W ↦ by
    dsimp [freqNext]
    have h1 := st.freq_nonneg (binParent ι) (prefixWord hlen_le W)
    have h2 : 0 ≤ c_next ι (prefixWord hlen_le W) (suffixWord hlen_le W) := by
      dsimp [c_next]; split_ifs <;> positivity
    positivity
  have hfreq_le_max : ∀ ι W, freqNext ι W ≤ (maxNext : ℤ) := fun ι W ↦ by
    by_cases hnew : isNew (ι, prefixWord hlen_le W, suffixWord hlen_le W)
    · let u : newFinset := ⟨(ι, prefixWord hlen_le W, suffixWord hlen_le W),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩⟩
      have heq_u : freqNext ι W = finalState.2 (rankEquiv u) := by
        have h1 := hfreqNext_new u; dsimp [u] at h1
        rwa [combineSplitWord_prefix_suffix] at h1
      rw [heq_u]
      exact ((hfinal_mem _ (rankEquiv u).2).2.trans (Int.self_le_toNat _)).trans
        (Int.ofNat_le.mpr (le_max_left _ _))
    · have hc0 : c_next ι (prefixWord hlen_le W) (suffixWord hlen_le W) = 0 := by
        dsimp [c_next]
        exact dite_eq_right hnew
      dsimp [freqNext]; rw [hc0, mul_zero, add_zero]
      have h1 := st.freq_le_max (binParent ι) (prefixWord hlen_le W)
      have h2 := wordEval_lt_pow hq2 hl.2.2.2.2 (suffixWord hlen_le W)
      have h3 : (q : ℤ) ^ st.len * (wordEval q l (suffixWord hlen_le W) : ℤ) ≤
          (q : ℤ) ^ m_next := by
        have hlt_z : (wordEval q l (suffixWord hlen_le W) : ℤ) ≤ (q : ℤ) ^ n_next := by
          exact_mod_cast h2.le
        calc (q : ℤ) ^ st.len * (wordEval q l (suffixWord hlen_le W) : ℤ)
            ≤ (q : ℤ) ^ st.len * (q : ℤ) ^ n_next :=
              mul_le_mul_of_nonneg_left hlt_z (pow_nonneg (by omega) _)
          _ = (q : ℤ) ^ (st.len + n_next) := (pow_add _ _ _).symm
          _ = (q : ℤ) ^ m_next := by congr 1; dsimp [n_next]; omega
      have hle4 : (st.maxFreq : ℤ) + (q : ℤ) ^ m_next ≤ (maxNext : ℤ) := by
        exact_mod_cast le_max_right (Int.toNat finalState.1) (st.maxFreq + q ^ m_next)
      linarith
  have hextra_le_max : ∀ x ∈ extraListNext, x ≤ (maxNext : ℤ) := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx1 | hx2
    · have h1 := st.extra_le_max x hx1
      have h2 : (st.maxFreq : ℤ) ≤ (maxNext : ℤ) := by
        exact_mod_cast (le_add_right le_rfl : st.maxFreq ≤ st.maxFreq + q ^ m_next).trans
          (le_max_right _ _)
      exact h1.trans h2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx2
      exact ((hfinal_mem i i.2).2.trans (Int.self_le_toNat _)).trans
        (Int.ofNat_le.mpr (le_max_left _ _))
  let st_next : SpectralStageData q m (k + 1) := {
    len := m_next, freq := freqNext, maxFreq := maxNext,
    freq_nonneg := hfreq_nonneg, freq_le_max := hfreq_le_max,
    extraList := extraListNext, extra_ge_two := hextra_ge2,
    extra_le_max := hextra_le_max, extra_q_sep := hextra_q_sep }
  -- Tail Fourier lower bound.
  have htail_bound : ∀ (ι : BinWord (k + 1)) (W : DigitWord m m_next),
      ε ^ 4 ≤ ‖fourierTransform (selfSimilarMeasure q D)
        ((t : ℝ) * (freqNext ι W : ℝ) / (q : ℝ) ^ m_next)‖ ^ 2 := by
    intro ι W
    have hq_pos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m_next := pow_pos hq_pos m_next
    have hsmall_bound : ∀ u : ℝ, 0 ≤ u → u < δ / 4 →
        ε ^ 4 ≤ ‖fourierTransform (selfSimilarMeasure q D) u‖ ^ 2 := by
      intro u hu0 hud
      have habs_u : |u| < δ := by rw [abs_of_nonneg hu0]; linarith
      have h0I : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (t : ℝ) := ⟨le_rfl, Nat.cast_nonneg t⟩
      have h1 := hη 0 h0I 0 u habs_u
      rw [hη0 0 h0I hδ.le, Nat.cast_zero, mul_zero, zero_add, zero_add] at h1
      have hsq : ε ^ 2 ≤ ‖fourierTransform (selfSimilarMeasure q D) u‖ ^ 2 :=
        pow_le_pow_left₀ hε.le h1 2
      have hpow4 : ε ^ 4 ≤ ε ^ 2 := by
        have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
        calc ε ^ 4 = ε ^ 2 * ε ^ 2 := by ring
          _ ≤ 1 * ε ^ 2 := mul_le_mul_of_nonneg_right hε2_le1 (sq_nonneg ε)
          _ = ε ^ 2 := one_mul _
      exact hpow4.trans hsq
    let P := prefixWord hlen_le W
    let J := suffixWord hlen_le W
    by_cases hJ0 : J = zeroWord m n_next
    · have hfreq_eq : freqNext ι W = st.freq (binParent ι) P := by
        dsimp [freqNext]
        rw [show suffixWord hlen_le W = zeroWord m n_next from hJ0,
          wordEval_zeroWord q m n_next l (hl.2.2.2.1 hl.neZero_m.pos), hc_zero]
        ring
      rw [hfreq_eq]
      have hunn : 0 ≤ (t : ℝ) * (st.freq (binParent ι) P : ℝ) / (q : ℝ) ^ m_next := by
        have := st.freq_nonneg (binParent ι) P; positivity
      have hult : (t : ℝ) * (st.freq (binParent ι) P : ℝ) / (q : ℝ) ^ m_next < δ / 4 := by
        have hle : (st.freq (binParent ι) P : ℝ) ≤ (st.maxFreq : ℝ) := by
          exact_mod_cast st.freq_le_max (binParent ι) P
        calc (t : ℝ) * (st.freq (binParent ι) P : ℝ) / (q : ℝ) ^ m_next
            ≤ (t : ℝ) * (st.maxFreq : ℝ) / (q : ℝ) ^ m_next := by gcongr
          _ = (t : ℝ) * (q : ℝ) ^ (-(m_next : ℤ)) * (st.maxFreq : ℝ) := by
              rw [zpow_neg, zpow_natCast]; ring
          _ < δ / 4 := hsmall_prev
      exact hsmall_bound _ hunn hult
    · by_cases hWJ : W ∈ Jnext
      · have hfreq_eq : freqNext ι W = (wordEval q l W : ℤ) := by
          dsimp [freqNext]
          rw [hc_core ι W hWJ, hJ_core (binParent ι) P (hJ_pref W hWJ), mul_zero, add_zero]
          have hsp := wordEval_split q hlen_le l W
          exact_mod_cast hsp.symm
        rw [hfreq_eq]
        obtain ⟨hWγ, hWsuff⟩ := (hJ_pad W).mp hWJ
        have heval_lt : (wordEval q l W : ℝ) < (q : ℝ) ^ γ := by
          have hsp := wordEval_split q hγ_lt_m.le l W
          rw [hWsuff, wordEval_zeroWord q m _ l (hl.2.2.2.1 hl.neZero_m.pos), mul_zero, add_zero]
            at hsp
          rw [hsp]
          exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 (prefixWord hγ_lt_m.le W)
        have hunn : 0 ≤ (t : ℝ) * ((wordEval q l W : ℤ) : ℝ) / (q : ℝ) ^ m_next := by positivity
        have hult : (t : ℝ) * ((wordEval q l W : ℤ) : ℝ) / (q : ℝ) ^ m_next < δ / 4 := by
          have hqγ_pos : (0 : ℝ) < (q : ℝ) ^ γ := pow_pos hq_pos γ
          have hmul_le : (t : ℝ) * (wordEval q l W : ℝ) ≤ (t : ℝ) * (q : ℝ) ^ γ :=
            mul_le_mul_of_nonneg_left heval_lt.le (Nat.cast_nonneg t)
          calc (t : ℝ) * ((wordEval q l W : ℤ) : ℝ) / (q : ℝ) ^ m_next
              ≤ (t : ℝ) * (q : ℝ) ^ γ / (q : ℝ) ^ m_next := by
                push_cast; exact div_le_div_of_nonneg_right hmul_le hqm_pos.le
            _ = (t : ℝ) * (q : ℝ) ^ ((γ : ℤ) - (m_next : ℤ)) := by
                rw [zpow_sub₀ hq_pos.ne', zpow_natCast, zpow_natCast]; ring
            _ < δ / 4 := hsmall_gap
        exact hsmall_bound _ hunn hult
      · have hnew : isNew (ι, P, J) := ⟨hJ0, by rwa [combineSplitWord_prefix_suffix]⟩
        let u : newFinset := ⟨(ι, P, J), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩⟩
        have harg : (t : ℝ) * (freqNext ι W : ℝ) / (q : ℝ) ^ m_next =
            zVal (ι, P, J) + (t : ℝ) * (q : ℝ) ^ rChoice u * (η 0 1 : ℝ) := by
          dsimp [freqNext, c_next, zVal, xVal, yVal]
          split_ifs with h
          · have hm_split : (q : ℝ) ^ m_next = (q : ℝ) ^ st.len * (q : ℝ) ^ n_next := by
              rw [← pow_add]; congr 1; dsimp [n_next]; omega
            push_cast
            field_simp [hqm_pos.ne', (pow_pos hq_pos st.len).ne', (pow_pos hq_pos n_next).ne']
            rw [hm_split]; ring
          · exact (h hnew).elim
        have hxI : xVal J ∈ Set.Icc (0 : ℝ) (t : ℝ) :=
          mul_wordEval_div_pow_mem_Icc hq2 hl.2.2.2.2 t J
        have hy_abs : |yVal ι P| < δ := by
          have hynn : 0 ≤ yVal ι P := by
            dsimp [yVal]; have := st.freq_nonneg (binParent ι) P; positivity
          have hylt : yVal ι P < δ / 4 := by
            dsimp [yVal]
            have hle : (st.freq (binParent ι) P : ℝ) ≤ (st.maxFreq : ℝ) := by
              exact_mod_cast st.freq_le_max (binParent ι) P
            calc (t : ℝ) * (st.freq (binParent ι) P : ℝ) / (q : ℝ) ^ m_next
                ≤ (t : ℝ) * (st.maxFreq : ℝ) / (q : ℝ) ^ m_next := by gcongr
              _ = (t : ℝ) * (q : ℝ) ^ (-(m_next : ℤ)) * (st.maxFreq : ℝ) := by
                  rw [zpow_neg, zpow_natCast]; ring
              _ < δ / 4 := hsmall_prev
          rw [abs_of_nonneg hynn]; linarith
        have hz_ge : ε ≤ ‖fourierTransform (selfSimilarMeasure q D) (zVal (ι, P, J))‖ := by
          rw [show zVal (ι, P, J) = xVal J + (t : ℝ) * (η (xVal J) (σChoice (ι, P, J)) : ℝ) +
            yVal ι P by dsimp [zVal]; ring]
          exact hη (xVal J) hxI (σChoice (ι, P, J)) (yVal ι P) hy_abs
        have hz_div : |zVal (ι, P, J) / (q : ℝ) ^ rChoice u| < δ := by
          rw [abs_div, abs_of_pos (pow_pos hq_pos (rChoice u))]
          exact (hrChoice u).2.1
        have hshift_eq : zVal (ι, P, J) + (t : ℝ) * (q : ℝ) ^ rChoice u * (η 0 1 : ℝ) =
            zVal (ι, P, J) + (q : ℝ) ^ rChoice u * (((t : ℤ) * (η 0 1 : ℤ) : ℤ) : ℝ) := by
          push_cast; ring
        rw [harg, hshift_eq, fourierTransform_selfSimilarMeasure_eq_mul (by omega) hD (rChoice u),
          norm_mul, fourierTransform_selfSimilarPartialMeasure_periodic (by omega)]
        have hpart_ge : ε ≤ ‖fourierTransform (selfSimilarPartialMeasure q D (rChoice u))
            (zVal (ι, P, J))‖ :=
          hz_ge.trans (norm_fourierTransform_selfSimilarMeasure_le_partial (by omega) hD _ _)
        have htail_eq :
            (zVal (ι, P, J) + (q : ℝ) ^ rChoice u * (((t : ℤ) * (η 0 1 : ℤ) : ℤ) : ℝ)) /
              (q : ℝ) ^ rChoice u =
            (0 : ℝ) + (t : ℝ) * (η 0 1 : ℝ) + zVal (ι, P, J) / (q : ℝ) ^ rChoice u := by
          push_cast; rw [add_div, mul_div_cancel_left₀ _ (pow_ne_zero _ hq_pos.ne')]; ring
        have h2 := mul_le_mul hpart_ge
          (hη 0 ⟨le_rfl, Nat.cast_nonneg t⟩ 1 _ hz_div) hε.le (norm_nonneg _)
        rw [← sq, ← htail_eq] at h2
        have hsq2 := pow_le_pow_left₀ (sq_nonneg ε) h2 2
        linarith [show (ε ^ 2) ^ 2 = ε ^ 4 by ring]
  let extraOf : BinWord (k + 1) → Finset ℤ := fun ι ↦
    (newFinset.filter (fun tr ↦ tr.1 = ι)).image
      (fun tr ↦ freqNext tr.1 (combineSplitWord hlen_le tr.2.1 tr.2.2))
  refine ⟨c_next, st_next, rfl, ⟨newList, rfl⟩, hc_zero, hc_core, fun _ _ ↦ rfl, htail_bound,
    extraOf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ι x hx
    obtain ⟨tr, htr, rfl⟩ := Finset.mem_image.mp hx
    have htr_new : tr ∈ newFinset := (Finset.mem_filter.mp htr).1
    rw [hfreqNext_new ⟨tr, htr_new⟩]
    exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨rankEquiv ⟨tr, htr_new⟩, rfl⟩)
  · intro ι x hx hmem_prev
    obtain ⟨tr, htr, rfl⟩ := Finset.mem_image.mp hx
    have htr_new : tr ∈ newFinset := (Finset.mem_filter.mp htr).1
    rw [hfreqNext_new ⟨tr, htr_new⟩] at hmem_prev
    have hle_init := hinit_ge _ hmem_prev
    have hN_pos : 0 < N := (rankEquiv ⟨tr, htr_new⟩).pos
    have h0_gt :=
      recAssignTable_zero_gt q m_next (η 0 1) baseIdx initBound condProp hex_exp hN_pos
    have hlt_val : initBound < finalState.2 (rankEquiv ⟨tr, htr_new⟩) := by
      have hq_le_init : initBound ≤ (q : ℤ) * initBound :=
        le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ q))
      rcases Nat.eq_zero_or_pos (rankEquiv ⟨tr, htr_new⟩).1 with h0 | hpos
      · have heq0 : rankEquiv ⟨tr, htr_new⟩ = ⟨0, hN_pos⟩ := Fin.ext h0
        rw [heq0]; linarith
      · have hsep0 := hfinal_sep ⟨0, hN_pos⟩ (rankEquiv ⟨tr, htr_new⟩) hpos
          (rankEquiv ⟨tr, htr_new⟩).2
        have hle0 : finalState.2 ⟨0, hN_pos⟩ ≤ (q : ℤ) * finalState.2 ⟨0, hN_pos⟩ :=
          le_mul_of_one_le_left (by linarith) (by exact_mod_cast (by omega : 1 ≤ q))
        linarith
    linarith
  · intro ι x hx
    obtain ⟨tr, htr, rfl⟩ := Finset.mem_image.mp hx
    have htr_new : tr ∈ newFinset := (Finset.mem_filter.mp htr).1
    rw [hfreqNext_new ⟨tr, htr_new⟩, (hrChoice ⟨tr, htr_new⟩).2.2]
    have hbase_nn : 0 ≤ baseFreq tr := by
      have := st.freq_nonneg (binParent tr.1) tr.2.1; positivity
    have hqr_ge1 : (1 : ℤ) ≤ (q : ℤ) ^ rChoice ⟨tr, htr_new⟩ := by
      exact_mod_cast Nat.one_le_pow _ q (by omega)
    have hb_ge1 : (1 : ℤ) ≤ (η 0 1 : ℤ) := by exact_mod_cast hb_pos
    have hmul1 : (1 : ℤ) ≤ (q : ℤ) ^ rChoice ⟨tr, htr_new⟩ * (η 0 1 : ℤ) :=
      one_le_mul_of_one_le_of_one_le hqr_ge1 hb_ge1
    have hmul2 : (q : ℤ) ^ m_next ≤
        (q : ℤ) ^ m_next * ((q : ℤ) ^ rChoice ⟨tr, htr_new⟩ * (η 0 1 : ℤ)) :=
      le_mul_of_one_le_right (pow_nonneg (by omega) _) hmul1
    linarith
  · intro ι
    ext x
    simp only [Set.mem_range, Set.mem_union, Set.mem_image, Finset.mem_coe, extraOf,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨W, rfl⟩
      let P := prefixWord hlen_le W
      let J := suffixWord hlen_le W
      by_cases hJ0 : J = zeroWord m n_next
      · left; left
        refine ⟨P, ?_⟩
        dsimp only [st_next, freqNext]
        rw [show suffixWord hlen_le W = zeroWord m n_next from hJ0,
          wordEval_zeroWord q m n_next l (hl.2.2.2.1 hl.neZero_m.pos), hc_zero]
        push_cast; ring
      · by_cases hWJ : W ∈ Jnext
        · left; right
          refine ⟨wordEval q l W, ⟨W, hWJ, rfl⟩, ?_⟩
          dsimp only [st_next, freqNext]
          rw [hc_core ι W hWJ, hJ_core (binParent ι) P (hJ_pref W hWJ), mul_zero, add_zero]
          have hsp := wordEval_split q hlen_le l W
          push_cast; exact_mod_cast hsp
        · right
          have hnew : isNew (ι, P, J) := ⟨hJ0, by rwa [combineSplitWord_prefix_suffix]⟩
          refine ⟨freqNext ι W,
            ⟨(ι, P, J), ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnew⟩, rfl⟩, ?_⟩, rfl⟩
          rw [combineSplitWord_prefix_suffix]
    · rintro ((⟨P, rfl⟩ | ⟨_, ⟨W, hW, rfl⟩, rfl⟩) | ⟨z, ⟨tr, ⟨_, rfl⟩, rfl⟩, rfl⟩)
      · refine ⟨combineSplitWord hlen_le P (zeroWord m n_next), ?_⟩
        dsimp only [st_next, freqNext]
        rw [prefixWord_combineSplitWord, suffixWord_combineSplitWord,
          wordEval_zeroWord q m n_next l (hl.2.2.2.1 hl.neZero_m.pos), hc_zero]
        push_cast; ring
      · refine ⟨W, ?_⟩
        dsimp only [st_next, freqNext]
        rw [hc_core ι W hW, hJ_core (binParent ι) (prefixWord hlen_le W) (hJ_pref W hW),
          mul_zero, add_zero]
        have hsp := wordEval_split q hlen_le l W
        push_cast; exact_mod_cast hsp.symm
      · exact ⟨combineSplitWord hlen_le tr.2.1 tr.2.2, rfl⟩
  · intro ι₁ ι₂ hne
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨tr₁, htr₁, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨tr₂, htr₂, heq⟩ := Finset.mem_image.mp hx₂
    obtain ⟨htr₁_new, hι₁⟩ := Finset.mem_filter.mp htr₁
    obtain ⟨htr₂_new, hι₂⟩ := Finset.mem_filter.mp htr₂
    rw [hfreqNext_new ⟨tr₁, htr₁_new⟩, hfreqNext_new ⟨tr₂, htr₂_new⟩] at heq
    have hu_eq : (⟨tr₁, htr₁_new⟩ : newFinset) = ⟨tr₂, htr₂_new⟩ :=
      rankEquiv.injective (hfinal_inj heq.symm)
    have htr_eq : tr₁ = tr₂ := congrArg Subtype.val hu_eq
    exact hne (hι₁.symm.trans ((congrArg Prod.fst htr_eq).trans hι₂))
  · intro ι₁ ι₂ hlast_ne
    let W₀ : DigitWord m m_next :=
      fun i ↦ distinguishedWord m (m_next - 1) hm2 (Fin.cast (by omega) i)
    have hW₀_notMem : W₀ ∉ Jnext :=
      distinguishedWord_notMem_zeroPad hm2 hγ_lt_m hJ_pad
    have hW₀_suff : suffixWord hlen_le W₀ = distJ := by
      ext i
      change (distinguishedWord m (m_next - 1) hm2
        (Fin.cast _ ⟨st.len + i.1, _⟩) : ℕ) =
        (distinguishedWord m (n_next - 1) hm2 (Fin.cast _ i) : ℕ)
      dsimp only [distinguishedWord, Fin.cast]
      split_ifs with h1 h2 h2 <;> first | rfl | omega
    have hW₀_pref : prefixWord hlen_le W₀ = zeroWord m st.len := by
      ext i
      change (distinguishedWord m (m_next - 1) hm2 (Fin.cast _ ⟨i.1, _⟩) : ℕ) =
        (zeroWord m st.len i : ℕ)
      dsimp only [distinguishedWord, Fin.cast]
      rw [zeroWord_apply]
      have : i.1 ≠ m_next - 1 := by omega
      simp [this]
    have hdistJ_ne : distJ ≠ zeroWord m n_next := by
      intro h
      have hlast : (distJ ⟨n_next - 1, by omega⟩ : ℕ) =
          (zeroWord m n_next ⟨n_next - 1, by omega⟩ : ℕ) :=
        congrArg (fun x : Fin m ↦ (x : ℕ)) (congrFun h ⟨n_next - 1, by omega⟩)
      dsimp only [distJ, distinguishedWord, Fin.cast] at hlast
      rw [zeroWord_apply] at hlast
      simp at hlast
    have hW₀_comb : combineSplitWord hlen_le (zeroWord m st.len) distJ = W₀ := by
      rw [← hW₀_pref, ← hW₀_suff, combineSplitWord_prefix_suffix]
    let tr₀ : Triple := (ι₁, zeroWord m st.len, distJ)
    have htr₀_new : isNew tr₀ := ⟨hdistJ_ne, by dsimp [tr₀]; rwa [hW₀_comb]⟩
    have htr₀_mem : tr₀ ∈ newFinset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr₀_new⟩
    refine ⟨freqNext ι₁ W₀, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨tr₀, Finset.mem_filter.mpr ⟨htr₀_mem, rfl⟩, ?_⟩
      dsimp [tr₀]; rw [hW₀_comb]
    · intro hmem2
      obtain ⟨tr₂, htr₂, heq⟩ := Finset.mem_image.mp hmem2
      obtain ⟨htr₂_new, hι₂⟩ := Finset.mem_filter.mp htr₂
      have heq' : freqNext tr₂.1 (combineSplitWord hlen_le tr₂.2.1 tr₂.2.2) =
          freqNext tr₀.1 (combineSplitWord hlen_le tr₀.2.1 tr₀.2.2) := by
        dsimp [tr₀]; rwa [hW₀_comb]
      rw [hfreqNext_new ⟨tr₂, htr₂_new⟩, hfreqNext_new ⟨tr₀, htr₀_mem⟩] at heq'
      have hu_eq : (⟨tr₂, htr₂_new⟩ : newFinset) = ⟨tr₀, htr₀_mem⟩ :=
        rankEquiv.injective (hfinal_inj heq')
      have htr_eq : tr₂ = tr₀ := congrArg Subtype.val hu_eq
      have hι_eq : ι₂ = ι₁ := hι₂.symm.trans (congrArg Prod.fst htr_eq)
      exact hlast_ne (congrArg binLast hι_eq.symm)

/-! ### 4. Complete Recursive Spectral Extension (Theorem 3.4) -/

private lemma wordEval_padZeroWord_eq {q m : ℕ} [NeZero m] {l : Fin m → ℕ} (hl0 : l 0 = 0)
    (r n : ℕ) (w : DigitWord m n) :
    wordEval q l (padZeroWord r w) = wordEval q l w := by
  rw [wordEval_split q (Nat.le_add_right n r) l (padZeroWord r w), prefixWord_padZeroWord]
  have hsuff : suffixWord (Nat.le_add_right n r) (padZeroWord r w) =
      fun i ↦ zeroWord m r ⟨i.1, by omega⟩ :=
    suffixWord_appendWord w (zeroWord m r)
  have heval0 : wordEval q l (suffixWord (Nat.le_add_right n r) (padZeroWord r w)) = 0 := by
    rw [hsuff, wordEval_def]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hl0]
  rw [heval0, mul_zero, add_zero]

/-- **Theorem 3.4 (Recursive spectral extension)**: given a recurrent enumeration $(a_k)$ of
$\mathcal{T}_+$, a prefix-closed increasing digit-word sequence $(\mathcal{J}_n)$ with $0 \in
\mathcal{J}_n$, and a sequence of stage states `st : ∀ k, SpectralStageData q m k` built by
successive carry steps satisfying the stagewise size conditions, the binary-indexed frequency
sets $\Lambda(I) = \bigcup_{k \ge 1} \Lambda_k(I|_k)$ satisfy:
1. $t \Lambda(I)$ is a spectrum of $\mu_{q,D}$ for every $t \in \mathcal{T}$;
2. $\Lambda(I) = \Lambda(\mathcal{J}) \cup E(I)$ where $E(I) \subseteq \mathbb{Z}_{> 0}$ is
   $q$-lacunary and disjoint from $\Lambda(\mathcal{J})$;
3. $\Lambda(I) \ne \Lambda(I')$ whenever $I \ne I'$;
4. $0 \in \Lambda(I) \subseteq \mathbb{Z}_{\ge 0}$. -/
theorem recursive_spectral_extension {q m : ℕ} {D : Finset ℤ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l)
    (hHad : IsHadamardTriple1D q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)))
    {a : ℕ → ℕ}
    (ha : IsRecurrentEnumeration
      (hadamardMultipliersPos q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ))) a)
    {Jseq : ∀ n : ℕ, Set (DigitWord m n)}
    (hJ_inc : let _ := hl.neZero_m; IsIncreasingWordSeq m Jseq)
    (hJ_pref : IsPrefixClosedWordSeq m Jseq)
    (st : ∀ k : ℕ, SpectralStageData q m k)
    (hst0_len : (st 0).len = 0)
    (hst0_freq : ∀ ι W, (st 0).freq ι W = 0)
    (hm_strict : StrictMono fun k ↦ (st k).len)
    (hextra_prefix : ∀ k : ℕ, ∃ L : List ℤ, (st (k + 1)).extraList = (st k).extraList ++ L)
    (c : ∀ k : ℕ, BinWord (k + 1) → DigitWord m (st k).len →
      DigitWord m (stageStep (fun j ↦ (st j).len) k) → ℤ)
    (hc_zero : ∀ k ι P,
      let _ := hl.neZero_m
      c k ι P (zeroWord m (stageStep (fun j ↦ (st j).len) k)) = 0)
    (hfreq_rec : ∀ k ι W,
      let hle : (st k).len ≤ (st (k + 1)).len := hm_strict.monotone (Nat.le_succ k)
      (st (k + 1)).freq ι W =
        (st k).freq (binParent ι) (prefixWord hle W) +
          (q : ℤ) ^ (st k).len * (wordEval q l (suffixWord hle W) : ℤ) +
          (q : ℤ) ^ (st (k + 1)).len * c k ι (prefixWord hle W) (suffixWord hle W))
    (hJ_core : ∀ k ι (W : DigitWord m (st k).len),
      W ∈ Jseq (st k).len → (st k).freq ι W = (wordEval q l W : ℤ))
    (epsOf : ℕ → ℝ) (heps_pos : ∀ t : ℕ, 0 < epsOf t)
    (htail_bound : ∀ k : ℕ, ∀ ι : BinWord (k + 1), ∀ W : DigitWord m (st (k + 1)).len,
      (epsOf (a k)) ^ 4 ≤ ‖fourierTransform (selfSimilarMeasure q D)
        ((a k : ℝ) * ((st (k + 1)).freq ι W : ℝ) / (q : ℝ) ^ (st (k + 1)).len)‖ ^ 2)
    (extraOf : ∀ k : ℕ, BinWord (k + 1) → Finset ℤ)
    (hextra_sub : ∀ k ι, (extraOf k ι : Set ℤ) ⊆ {x : ℤ | x ∈ (st (k + 1)).extraList})
    (hextra_new : ∀ k ι x, x ∈ extraOf k ι → x ∉ (st k).extraList)
    (hextra_ge_pow : ∀ k ι x, x ∈ extraOf k ι → (q : ℤ) ^ (st (k + 1)).len ≤ x)
    (hextra_decomp : ∀ k ι,
      Set.range (fun W : DigitWord m (st (k + 1)).len ↦ ((st (k + 1)).freq ι W : ℝ)) =
        Set.range (fun P : DigitWord m (st k).len ↦ ((st k).freq (binParent ι) P : ℝ)) ∪
        (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (st (k + 1)).len)) ∪
        (((↑) : ℤ → ℝ) '' (extraOf k ι : Set ℤ)))
    (hextra_last : ∀ k ι₁ ι₂, binLast ι₁ ≠ binLast ι₂ →
      ∃ lam : ℤ, lam ∈ extraOf k ι₁ ∧ lam ∉ extraOf k ι₂) :
    let Λ : BinSeq → Set ℝ := fun I ↦
      ⋃ k : ℕ, Set.range fun W : DigitWord m (st (k + 1)).len ↦
        ((st (k + 1)).freq (binPrefix (k + 1) I) W : ℝ)
    (∀ I : BinSeq, ∀ t ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)),
      IsSpectrum (selfSimilarMeasure q D) ((fun x : ℝ ↦ (t : ℝ) * x) '' Λ I)) ∧
    (∀ I : BinSeq, ∃ E_I : Set ℝ,
      Λ I = wordSpectrum q l Jseq ∪ E_I ∧
      Disjoint E_I (wordSpectrum q l Jseq) ∧
      (∀ x ∈ E_I, ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)) ∧
      IsLacunary (q : ℝ) E_I) ∧
    (∀ I I' : BinSeq, I ≠ I' → Λ I ≠ Λ I') ∧
    (∀ I : BinSeq, (0 : ℝ) ∈ Λ I ∧ ∀ x ∈ Λ I, ∃ n : ℕ, x = (n : ℝ)) := by
  let _ := hl.neZero_m
  have hJ_inc' : IsIncreasingWordSeq m Jseq := hJ_inc
  have hq2 : 2 ≤ q := hl.two_le_q
  have hm2 : 2 ≤ m := hl.1
  have hD : D.Nonempty := hHad.nonempty_left
  have hl0 : l 0 = 0 := hl.2.2.2.1 hl.neZero_m.pos
  have hD_card2 : 2 ≤ D.card := by
    have hc : D.card = (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)).card := hHad.card_eq
    have hinj : Function.Injective (fun i : Fin m ↦ (l i : ℤ)) :=
      fun _ _ h ↦ hl.2.2.1.injective (Int.ofNat.inj h)
    rw [hc, Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hm2
  let mseq : ℕ → ℕ := fun k ↦ (st k).len
  have hm0 : mseq 0 = 0 := hst0_len
  have hextra_list_mono : ∀ {j k : ℕ}, j ≤ k → ∀ x ∈ (st j).extraList, x ∈ (st k).extraList := by
    intro j k hjk x hx
    induction hjk with
    | refl => exact hx
    | @step k _ ih =>
      obtain ⟨L, hL⟩ := hextra_prefix k
      rw [hL]
      exact List.mem_append_left L ih
  let cBranch : BinSeq → ∀ k : ℕ, DigitWord m (mseq k) → DigitWord m (stageStep mseq k) → ℤ :=
    fun I k P J ↦ c k (binPrefix (k + 1) I) P J
  have hfreq_eq_carry : ∀ (I : BinSeq) (k : ℕ) (W : DigitWord m (mseq k)),
      (st k).freq (binPrefix k I) W =
        recursiveCarryFreq q m l mseq hm_strict (cBranch I) k W := by
    intro I k
    induction k with
    | zero =>
      intro W
      rw [hst0_freq, recursiveCarryFreq_zero]
    | succ k ih =>
      intro W
      have h1 := hfreq_rec k (binPrefix (k + 1) I) W
      dsimp only at h1
      have hih' : ∀ P : DigitWord m (st k).len,
          (st k).freq (binPrefix k I) P =
            recursiveCarryFreq q m l (fun j ↦ (st j).len) hm_strict (cBranch I) k P := ih
      rw [h1, binParent_binPrefix, hih', recursiveCarryFreq_succ]
  let Λ : BinSeq → Set ℝ := fun I ↦
    ⋃ k : ℕ, Set.range fun W : DigitWord m (mseq (k + 1)) ↦
      ((st (k + 1)).freq (binPrefix (k + 1) I) W : ℝ)
  let Λk : BinSeq → ℕ → Set ℝ := fun I k ↦
    Set.range fun W : DigitWord m (mseq k) ↦ ((st k).freq (binPrefix k I) W : ℝ)
  have hΛk_eq : ∀ I k, Λk I k = recursiveCarryFreqSet q m l mseq hm_strict (cBranch I) k := by
    intro I k; ext x
    rw [recursiveCarryFreqSet_def]
    simp only [Λk, Set.mem_range, hfreq_eq_carry I k]
  have hΛk_sub : ∀ I k, Λk I k ⊆ Λk I (k + 1) := by
    intro I k; rw [hΛk_eq, hΛk_eq]
    exact recursiveCarryFreqSet_subset_succ hl0 hm_strict
      (fun k' P ↦ hc_zero k' (binPrefix (k' + 1) I) P) k
  have hΛk_mono : ∀ I {j k : ℕ}, j ≤ k → Λk I j ⊆ Λk I k := by
    intro I j k hjk
    induction hjk with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans (hΛk_sub I k)
  have hΛ_eq_all : ∀ I : BinSeq, Λ I = ⋃ k : ℕ, Λk I k := by
    intro I; ext x
    simp only [Λ, Λk, Set.mem_iUnion, mseq]
    exact ⟨fun ⟨k, hx⟩ ↦ ⟨k + 1, hx⟩, fun ⟨k, hx⟩ ↦ by
      rcases k with _ | k
      · exact ⟨0, hΛk_sub I 0 hx⟩
      · exact ⟨k, hx⟩⟩
  have hpart4 : ∀ I : BinSeq, (0 : ℝ) ∈ Λ I ∧ ∀ x ∈ Λ I, ∃ n : ℕ, x = (n : ℝ) := by
    intro I
    refine ⟨?_, ?_⟩
    · rw [hΛ_eq_all]
      refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      rw [hΛk_eq]
      exact zero_mem_recursiveCarryFreqSet hl0 hm_strict
        (fun k' P ↦ hc_zero k' (binPrefix (k' + 1) I) P) 0
    · intro x hx
      obtain ⟨k, W, rfl⟩ := Set.mem_iUnion.mp hx
      have hnn := (st (k + 1)).freq_nonneg (binPrefix (k + 1) I) W
      refine ⟨((st (k + 1)).freq (binPrefix (k + 1) I) W).toNat, ?_⟩
      dsimp only
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
  have hpart1 : ∀ I : BinSeq,
      ∀ t ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)),
        IsSpectrum (selfSimilarMeasure q D) ((fun x : ℝ ↦ (t : ℝ) * x) '' Λ I) := by
    intro I
    have hpos_spec : ∀ t ∈ hadamardMultipliersPos q D
        (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)),
        IsSpectrum (selfSimilarMeasure q D) ((fun x : ℝ ↦ ((t : ℤ) : ℝ) * x) '' Λ I) := by
      intro t ht
      have hinf : {k : ℕ | a k = t}.Infinite := ha.2 t ht
      let φ : ℕ → ℕ := Nat.rec (Classical.choose hinf.nonempty)
        (fun _ prev ↦ Classical.choose (hinf.exists_gt prev))
      have hφ_eq : ∀ j : ℕ, a (φ j) = t := by
        intro j; induction j with
        | zero => exact Classical.choose_spec hinf.nonempty
        | succ j _ => exact (Classical.choose_spec (hinf.exists_gt (φ j))).1
      have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
        (Classical.choose_spec (hinf.exists_gt (φ j))).2
      let b : ℕ → ℕ := fun j ↦ mseq (φ j + 1)
      have hb_strict : StrictMono b := fun i j hij ↦
        hm_strict (Nat.add_lt_add_right (hφ_strict hij) 1)
      let Λsub : ℕ → Set ℝ := fun j ↦
        (fun x : ℝ ↦ ((t : ℤ) : ℝ) * x) '' Λk I (φ j + 1)
      have hsub_sub : ∀ j : ℕ, Λsub j ⊆ Λsub (j + 1) := fun j ↦
        Set.image_mono (hΛk_mono I (Nat.add_le_add_right (hφ_strict.monotone (Nat.le_succ j)) 1))
      have hunion_eq : (⋃ j : ℕ, Λsub j) =
          (fun x : ℝ ↦ ((t : ℤ) : ℝ) * x) '' Λ I := by
        ext y
        simp only [Λsub, Set.mem_iUnion, Set.mem_image, Λ, Λk, mseq]
        constructor
        · rintro ⟨j, x, ⟨W, hxW⟩, hxy⟩; exact ⟨_, ⟨φ j, W, rfl⟩, hxW ▸ hxy⟩
        · rintro ⟨x, ⟨k, W, rfl⟩, hxy⟩
          have hk_le : k ≤ φ k := hφ_strict.id_le k
          have hmem_k : ((st (k + 1)).freq (binPrefix (k + 1) I) W : ℝ) ∈ Λk I (k + 1) := ⟨W, rfl⟩
          obtain ⟨W', hW'⟩ := hΛk_mono I (Nat.add_le_add_right hk_le 1) hmem_k
          refine ⟨k, _, ⟨W', rfl⟩, ?_⟩
          dsimp only at hW' ⊢
          exact (congrArg (fun z : ℝ ↦ ((t : ℤ) : ℝ) * z) hW').trans hxy
      rw [← hunion_eq]
      refine isSpectrum_selfSimilarMeasure_iUnion hq2 D b
        (fun j ↦ (Nat.succ_pos (φ j)).trans_le (hm_strict.id_le (φ j + 1))) hb_strict Λsub hsub_sub
        (fun j ↦ ?_) ⟨epsOf t ^ 4, pow_pos (heps_pos t) 4, fun j _ ⟨_, ⟨W, hW⟩, hxy⟩ ↦ ?_⟩
      · dsimp only [Λsub]
        rw [hΛk_eq]
        exact isSpectrum_intScale_recursiveCarryFreqSet hl.2.2.1.injective hHad ht.2
          (Int.ofNat_ne_zero.mpr ht.1.ne') hm0 hm_strict _ (φ j + 1)
      · rw [← hxy, ← hW]
        have hb := htail_bound (φ j) (binPrefix (φ j + 1) I) W
        rw [hφ_eq j] at hb
        have harg : (((t : ℤ) : ℝ) * ((st (φ j + 1)).freq (binPrefix (φ j + 1) I) W : ℝ)) /
            (q : ℝ) ^ b j =
            (t : ℝ) * ((st (φ j + 1)).freq (binPrefix (φ j + 1) I) W : ℝ) /
              (q : ℝ) ^ (st (φ j + 1)).len := by
          dsimp [b, mseq]; push_cast; rfl
        rwa [harg]
    intro t ht
    have ht_ne : t ≠ 0 := fun h0 ↦ zero_notMem_hadamardMultipliers hD_card2 (h0 ▸ ht)
    rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
    · have hcast_neg : (((-t).natAbs : ℕ) : ℤ) = -t :=
        Int.natAbs_of_nonneg (by omega : 0 ≤ -t)
      have hpos : (-t).natAbs ∈ hadamardMultipliersPos q D
          (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)) := by
        refine ⟨by omega, ?_⟩
        rw [hcast_neg]
        exact (neg_mem_hadamardMultipliers_iff q D _ t).mpr ht
      have hspec_neg := hpos_spec (-t).natAbs hpos
      have hcast : ((((-t).natAbs : ℕ) : ℤ) : ℝ) = -(t : ℝ) := by
        exact_mod_cast hcast_neg
      have himg : ((fun x : ℝ ↦ (t : ℝ) * x) '' Λ I) =
          -((fun x : ℝ ↦ ((((-t).natAbs : ℕ) : ℤ) : ℝ) * x) '' Λ I) := by
        ext y
        simp only [Set.mem_image, Set.mem_neg, hcast]
        constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by ring⟩
        · rintro ⟨x, hx, hxy⟩; exact ⟨x, hx, by linarith⟩
      rw [himg]
      exact (isSpectrum_neg (selfSimilarMeasure q D) _).mpr hspec_neg
    · have hmem : t.natAbs ∈ hadamardMultipliersPos q D
          (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)) := by
        refine ⟨by omega, ?_⟩
        rwa [Int.natAbs_of_nonneg ht_pos.le]
      have hspec := hpos_spec t.natAbs hmem
      have hcast : (((t.natAbs : ℕ) : ℤ) : ℝ) = (t : ℝ) := by
        exact_mod_cast Int.natAbs_of_nonneg ht_pos.le
      rwa [hcast] at hspec
  have hJ_cast : ∀ {a b : ℕ} (h : a = b) (u : DigitWord m a),
      u ∈ Jseq a → (h ▸ u) ∈ Jseq b := by
    rintro a _ rfl u hu; exact hu
  have heval_cast : ∀ {a b : ℕ} (h : a = b) (u : DigitWord m a),
      wordEval q l (h ▸ u) = wordEval q l u := by
    rintro a _ rfl u; rfl
  let E_of : BinSeq → Set ℝ := fun I ↦
    ⋃ k : ℕ, ((↑) : ℤ → ℝ) '' (extraOf k (binPrefix (k + 1) I) : Set ℤ)
  have hdecomp_all : ∀ I : BinSeq, Λ I = wordSpectrum q l Jseq ∪ E_of I := by
    intro I
    have hΛk_union : ∀ k : ℕ,
        Λk I k =
          (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (mseq k))) ∪
          (⋃ j ∈ Finset.range k,
            ((↑) : ℤ → ℝ) '' (extraOf j (binPrefix (j + 1) I) : Set ℤ)) := by
      intro k
      induction k with
      | zero =>
        ext x
        simp only [Λk, mseq, Finset.range_zero, Finset.notMem_empty, Set.iUnion_of_empty,
          Set.iUnion_empty, Set.union_empty, Set.mem_range, Set.mem_image]
        constructor
        · rintro ⟨W, rfl⟩
          rw [hst0_freq, Int.cast_zero]
          exact ⟨0, ⟨zeroWord m (st 0).len, hJ_inc'.2.1 (st 0).len,
            wordEval_zeroWord q m _ l hl0⟩, Nat.cast_zero⟩
        · rintro ⟨_, ⟨W, _, rfl⟩, rfl⟩
          have hw0 : wordEval q l W = 0 := by
            rw [wordEval_def]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hi0 : i.1 < 0 := by have := i.2; omega
            exact (Nat.not_lt_zero _ hi0).elim
          refine ⟨zeroWord m (st 0).len, ?_⟩
          rw [hst0_freq, hw0, Int.cast_zero, Nat.cast_zero]
      | succ k ih =>
        have hdec := hextra_decomp k (binPrefix (k + 1) I)
        rw [binParent_binPrefix] at hdec
        change Λk I (k + 1) = Λk I k ∪ (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (mseq (k + 1)))) ∪
          (((↑) : ℤ → ℝ) '' (extraOf k (binPrefix (k + 1) I) : Set ℤ)) at hdec
        rw [hdec, ih, Finset.range_add_one]
        have hcore_sub :
            (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (mseq k))) ⊆
            (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (mseq (k + 1)))) := by
          rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
          have hle : mseq k ≤ mseq (k + 1) := hm_strict.monotone (Nat.le_succ k)
          let r := mseq (k + 1) - mseq k
          have hlen : mseq k + r = mseq (k + 1) := by dsimp [r]; omega
          have hpad_raw : padZeroWord r W ∈ Jseq (mseq k + r) :=
            hJ_inc'.padZeroWord_mem r (mseq k) W hW
          refine ⟨wordEval q l (hlen ▸ padZeroWord r W),
            ⟨hlen ▸ padZeroWord r W, hJ_cast hlen _ hpad_raw, rfl⟩, ?_⟩
          rw [heval_cast hlen, wordEval_padZeroWord_eq hl0]
        ext x
        simp only [Set.mem_union, Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
        tauto
    ext x
    rw [hΛ_eq_all, wordSpectrum_def, wordSpectrumNat_def]
    simp only [Set.mem_iUnion, hΛk_union, Set.mem_union, Finset.mem_range, E_of, Set.mem_image]
    constructor
    · rintro ⟨k, (⟨_, ⟨W, hW, rfl⟩, rfl⟩ | ⟨j, _, z, hz, rfl⟩)⟩
      · exact Or.inl ⟨wordEval q l W, ⟨mseq k, W, hW, rfl⟩, rfl⟩
      · exact Or.inr ⟨j, z, hz, rfl⟩
    · rintro (⟨_, ⟨n, W, hW, rfl⟩, rfl⟩ | ⟨j, z, hz, rfl⟩)
      · have hle : n ≤ mseq n := hm_strict.id_le n
        let r := mseq n - n
        have hlen : n + r = mseq n := by dsimp [r]; omega
        have hpad_raw : padZeroWord r W ∈ Jseq (n + r) :=
          hJ_inc'.padZeroWord_mem r n W hW
        refine ⟨n, Or.inl ⟨wordEval q l (hlen ▸ padZeroWord r W),
          ⟨hlen ▸ padZeroWord r W, hJ_cast hlen _ hpad_raw, rfl⟩, ?_⟩⟩
        rw [heval_cast hlen, wordEval_padZeroWord_eq hl0]
      · exact ⟨j + 1, Or.inr ⟨j, Nat.lt_succ_self j, z, hz, rfl⟩⟩
  have hdisj_all : ∀ I : BinSeq, Disjoint (E_of I) (wordSpectrum q l Jseq) := by
    intro I
    rw [Set.disjoint_left]
    intro x hx_e hcore
    have hx_e' : ∃ (k : ℕ) (z : ℤ), z ∈ extraOf k (binPrefix (k + 1) I) ∧ (z : ℝ) = x := by
      simpa [E_of] using hx_e
    obtain ⟨k, z, hz, rfl⟩ := hx_e'
    rw [wordSpectrum_def, wordSpectrumNat_def] at hcore
    have hcore' : ∃ (N : ℕ) (U : DigitWord m N),
        U ∈ Jseq N ∧ ((wordEval q l U : ℕ) : ℝ) = (z : ℝ) := by
      simpa using hcore
    obtain ⟨N, U, hU, hzeq⟩ := hcore'
    have hz_nat : z = (wordEval q l U : ℤ) := Int.cast_injective hzeq.symm
    let M : ℕ := max N (mseq (k + 1))
    let rU : ℕ := M - N
    have hlenU : N + rU = M := by dsimp [rU, M]; omega
    have hU'_raw : padZeroWord rU U ∈ Jseq (N + rU) := hJ_inc'.padZeroWord_mem rU N U hU
    have hU'_mem : (hlenU ▸ padZeroWord rU U) ∈ Jseq M := hJ_cast hlenU _ hU'_raw
    have heval_U' : wordEval q l (hlenU ▸ padZeroWord rU U) = wordEval q l U := by
      rw [heval_cast hlenU, wordEval_padZeroWord_eq hl0 rU N U]
    have hle_M : mseq (k + 1) ≤ M := le_max_right N (mseq (k + 1))
    let W_core : DigitWord m (mseq (k + 1)) := prefixWord hle_M (hlenU ▸ padZeroWord rU U)
    have hW_core_mem : W_core ∈ Jseq (mseq (k + 1)) :=
      hJ_pref.prefixWord_mem hle_M (hlenU ▸ padZeroWord rU U) hU'_mem
    have hfreq_core : (st (k + 1)).freq (binPrefix (k + 1) I) W_core =
        (wordEval q l W_core : ℤ) := hJ_core (k + 1) (binPrefix (k + 1) I) W_core hW_core_mem
    have hz_in_range : (z : ℝ) ∈ Λk I (k + 1) := by
      have hdec := hextra_decomp k (binPrefix (k + 1) I)
      rw [binParent_binPrefix] at hdec
      change Λk I (k + 1) = _ at hdec
      rw [hdec]
      exact Or.inr ⟨z, hz, rfl⟩
    obtain ⟨W_extra, hW_extra⟩ := hz_in_range
    have hW_extra_eq : (st (k + 1)).freq (binPrefix (k + 1) I) W_extra = z :=
      Int.cast_injective hW_extra
    have hW_ne : W_extra ≠ W_core := by
      intro heq_W
      subst heq_W
      have hlt_pow : (wordEval q l W_core : ℤ) < (q : ℤ) ^ (mseq (k + 1)) := by
        exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 W_core
      have hge_pow := hextra_ge_pow k (binPrefix (k + 1) I) z hz
      linarith [hW_extra_eq, hfreq_core]
    have h1_mem : 1 ∈ hadamardMultipliers q D (Finset.univ.image fun i : Fin m ↦ (l i : ℤ)) :=
      one_mem_hadamardMultipliers hHad
    have hsum := sum_norm_fourierTransform_recursiveCarryFreq_sq_eq_one hl.2.2.1.injective hHad
      h1_mem one_ne_zero hm0 hm_strict (cBranch I) (k + 1)
      (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ))
    have := isProbabilityMeasure_selfSimilarPartialMeasure q hD (mseq (k + 1))
    have hpair :
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
          (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_extra :
              ℤ) : ℝ))‖ ^ 2 +
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
          (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_core :
              ℤ) : ℝ))‖ ^ 2 ≤
        ∑ W : DigitWord m (mseq (k + 1)),
          ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
            (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
              (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W :
                ℤ) : ℝ))‖ ^ 2 := by
      have hsub : ({W_extra, W_core} : Finset (DigitWord m (mseq (k + 1)))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun W : DigitWord m (mseq (k + 1)) ↦
          ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
            (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
              (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W :
                ℤ) : ℝ))‖ ^ 2)
        hsub (fun _ _ _ ↦ sq_nonneg _)
      rwa [Finset.sum_pair hW_ne] at hle
    rw [hsum] at hpair
    have harg_extra :
        -(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_extra :
            ℤ) : ℝ) =
          0 + (q : ℝ) ^ (mseq (k + 1)) *
            ((wordEval q l (suffixWord hle_M (hlenU ▸ padZeroWord rU U)) : ℤ) : ℝ) := by
      rw [← hfreq_eq_carry, hW_extra_eq, hz_nat, ← heval_U',
        wordEval_split q hle_M l (hlenU ▸ padZeroWord rU U), hfreq_core]
      push_cast; ring
    have harg_core :
        -(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
          (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_core :
            ℤ) : ℝ) = 0 := by
      rw [← hfreq_eq_carry]; push_cast; ring
    have hdiag1 :
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
          (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_extra :
              ℤ) : ℝ))‖ ^ 2 = 1 := by
      rw [harg_extra, fourierTransform_selfSimilarPartialMeasure_periodic (by omega),
        fourierTransform_zero, norm_one, one_pow]
    have hdiag2 :
        ‖fourierTransform (selfSimilarPartialMeasure q D (mseq (k + 1)))
          (-(((st (k + 1)).freq (binPrefix (k + 1) I) W_core : ℤ) : ℝ) +
            (((1 : ℤ) * recursiveCarryFreq q m l mseq hm_strict (cBranch I) (k + 1) W_core :
              ℤ) : ℝ))‖ ^ 2 = 1 := by
      rw [harg_core, fourierTransform_zero, norm_one, one_pow]
    linarith
  have hpart2 : ∀ I : BinSeq, ∃ E_I : Set ℝ,
      Λ I = wordSpectrum q l Jseq ∪ E_I ∧
      Disjoint E_I (wordSpectrum q l Jseq) ∧
      (∀ x ∈ E_I, ∃ n : ℕ, 0 < n ∧ x = (n : ℝ)) ∧
      IsLacunary (q : ℝ) E_I := by
    intro I
    have hE_mem_iff : ∀ x : ℝ, x ∈ E_of I ↔
        ∃ (k : ℕ) (z : ℤ), z ∈ extraOf k (binPrefix (k + 1) I) ∧ (z : ℝ) = x := by
      intro x; simp [E_of]
    refine ⟨E_of I, hdecomp_all I, hdisj_all I, ?_, ?_⟩
    · intro x hx
      obtain ⟨k, z, hz, rfl⟩ := (hE_mem_iff x).mp hx
      have hz2 := (st (k + 1)).extra_ge_two z (hextra_sub k _ hz)
      refine ⟨z.toNat, by omega, ?_⟩
      exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm
    · have hq_gt1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
      refine isLacunary_of_subset_posNat hq_gt1
        ⟨{n : ℕ | ((n : ℤ) : ℝ) ∈ E_of I}, fun n hn ↦ ?_, ?_⟩ ?_
      · obtain ⟨k, z, hz, heq⟩ := (hE_mem_iff _).mp hn
        have hz2 := (st (k + 1)).extra_ge_two z (hextra_sub k _ hz)
        have hzeq : z = (n : ℤ) := Int.cast_injective heq
        omega
      · ext x
        simp only [Set.mem_image, Set.mem_ofPred_eq]
        constructor
        · intro hx
          obtain ⟨k, z, hz, rfl⟩ := (hE_mem_iff x).mp hx
          have hz2 := (st (k + 1)).extra_ge_two z (hextra_sub k _ hz)
          have hznat : ((z.toNat : ℤ) : ℝ) = (z : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ z)
          exact ⟨z.toNat, hznat ▸ hx, hznat⟩
        · rintro ⟨n, hn, rfl⟩; exact hn
      · intro x hx y hy hlt
        obtain ⟨k₁, z₁, hz₁, rfl⟩ := (hE_mem_iff x).mp hx
        obtain ⟨k₂, z₂, hz₂, rfl⟩ := (hE_mem_iff y).mp hy
        have hz12 : z₁ < z₂ := Int.cast_lt.mp hlt
        let K := max (k₁ + 1) (k₂ + 1)
        have hz₁_mem : z₁ ∈ (st K).extraList :=
          hextra_list_mono (le_max_left _ _) z₁ (hextra_sub k₁ _ hz₁)
        have hz₂_mem : z₂ ∈ (st K).extraList :=
          hextra_list_mono (le_max_right _ _) z₂ (hextra_sub k₂ _ hz₂)
        obtain ⟨i₁, hi₁_lt, hi₁_eq⟩ := List.mem_iff_getElem.mp hz₁_mem
        obtain ⟨i₂, hi₂_lt, hi₂_eq⟩ := List.mem_iff_getElem.mp hz₂_mem
        have hi_lt : (⟨i₁, hi₁_lt⟩ : Fin (st K).extraList.length) < ⟨i₂, hi₂_lt⟩ := by
          by_contra hnot
          rcases eq_or_lt_of_le (Nat.not_lt.mp hnot) with heq | hgt
          · subst heq; linarith [hi₁_eq, hi₂_eq]
          · have hsep := (st K).extra_q_sep ⟨i₂, hi₂_lt⟩ ⟨i₁, hi₁_lt⟩ hgt
            have hsep' : (q : ℤ) * z₂ < z₁ := by
              rw [← hi₂_eq, ← hi₁_eq]; exact hsep
            have h2 := (st K).extra_ge_two z₂ hz₂_mem
            have hmul : z₂ ≤ (q : ℤ) * z₂ :=
              le_mul_of_one_le_left (by omega) (by exact_mod_cast (by omega : 1 ≤ q))
            linarith
        have hsep := (st K).extra_q_sep ⟨i₁, hi₁_lt⟩ ⟨i₂, hi₂_lt⟩ hi_lt
        have hsep' : (q : ℤ) * z₁ < z₂ := by
          rw [← hi₁_eq, ← hi₂_eq]; exact hsep
        exact_mod_cast hsep'.le
  have hpart3 : ∀ I I' : BinSeq, I ≠ I' → Λ I ≠ Λ I' := by
    intro I I' hne
    obtain ⟨k, _, hlast_ne⟩ := exists_first_diff_of_ne_binSeq hne
    have hlast_ne' : binLast (binPrefix (k + 1) I) ≠ binLast (binPrefix (k + 1) I') := hlast_ne
    obtain ⟨lam, hlam_in, hlam_not⟩ :=
      hextra_last k (binPrefix (k + 1) I) (binPrefix (k + 1) I') hlast_ne'
    intro hΛ_eq
    have hmem_E : ((lam : ℤ) : ℝ) ∈ E_of I := by
      simp only [E_of, Set.mem_iUnion, Set.mem_image]
      exact ⟨k, lam, hlam_in, rfl⟩
    have hmem_I : ((lam : ℤ) : ℝ) ∈ Λ I := by
      rw [hdecomp_all I]; exact Or.inr hmem_E
    rw [hΛ_eq, hdecomp_all I'] at hmem_I
    rcases hmem_I with hcore | hextra'
    · exact Set.disjoint_left.mp (hdisj_all I) hmem_E hcore
    · have hextra'' : ∃ (k' : ℕ) (z' : ℤ),
          z' ∈ extraOf k' (binPrefix (k' + 1) I') ∧ (z' : ℝ) = (lam : ℝ) := by
        simpa [E_of] using hextra'
      obtain ⟨k', z', hz', heq⟩ := hextra''
      have hlam_eq : z' = lam := Int.cast_injective heq
      subst hlam_eq
      rcases lt_trichotomy k' k with hlt | rfl | hgt
      · have hprev : z' ∈ (st k).extraList :=
          hextra_list_mono (Nat.succ_le_of_lt hlt) z' (hextra_sub k' _ hz')
        exact hextra_new k (binPrefix (k + 1) I) z' hlam_in hprev
      · exact hlam_not hz'
      · have hprev : z' ∈ (st k').extraList :=
          hextra_list_mono (Nat.succ_le_of_lt hgt) z' (hextra_sub k _ hlam_in)
        exact hextra_new k' (binPrefix (k' + 1) I') z' hz' hprev
  exact ⟨hpart1, hpart2, hpart3, hpart4⟩

end Papers.arxiv_2610_26146
