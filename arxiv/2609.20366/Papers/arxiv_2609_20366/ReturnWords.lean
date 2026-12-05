module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Erik Kalviainen, J. Shallit,
   "Brown-Gerver-Ramsey Theorems in Small Dimensions", arXiv:2609.20366,
   https://arxiv.org/abs/2609.20366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20366.TernaryWalk
public import Papers.arxiv_2609_20366.WordMorphism

/-!
# Return Words, Morphic Structure, and Transition Table (`arXiv:2609.20366`, Section 4)

Formalization of the second half of Section 4 (Proposition 8 and Table 1) of Stijn Cambie,
Erik Kalviainen, and J. Shallit, *Brown-Gerver-Ramsey Theorems in Small Dimensions*
(`arXiv:2609.20366`, `shortversion9.tex`).

## Main declarations

- **State encoding and $3$-uniform morphism $\mu$**:
  - `Papers.arxiv_2609_20366.statePair`, `Papers.arxiv_2609_20366.pairState`,
    `Papers.arxiv_2609_20366.pairState_statePair`, `Papers.arxiv_2609_20366.statePair_pairState`,
    `Papers.arxiv_2609_20366.statePair_injective`,
    `Papers.arxiv_2609_20366.statePair_pairState_aSeq_bSeq`:
    bijection between `Fin 4` and the four sign pairs `{(1, 1), (1, -1), (-1, 1), (-1, -1)}`
    ($A, B, C, D$).
  - `Papers.arxiv_2609_20366.muMorphism`, `Papers.arxiv_2609_20366.isProlongable_muMorphism`,
    `Papers.arxiv_2609_20366.muMorphism_fixedPoint_eq_pairState`,
    `Papers.arxiv_2609_20366.muMorphism_fixedPoint_eq`,
    `Papers.arxiv_2609_20366.muMorphism_fixedPoint_eq_zero_iff`,
    `Papers.arxiv_2609_20366.isPrimitive_muMorphism`: the $3$-uniform primitive prolongable
    morphism `0 ↦ 010`, `1 ↦ 232`, `2 ↦ 101`, `3 ↦ 323` generating
    $((a_n, b_n))_{n \ge 0}$, whose `0` ($A$) positions are `coreSet`.
- **Return morphisms $\varphi$ and $\eta$**:
  - `Papers.arxiv_2609_20366.phiMorphism`, `Papers.arxiv_2609_20366.etaHom`,
    `Papers.arxiv_2609_20366.isStrictlyProlongable_phiMorphism`,
    `Papers.arxiv_2609_20366.isNonerasing_etaHom`,
    `Papers.arxiv_2609_20366.isPrimitive_phiMorphism`, `Papers.arxiv_2609_20366.mu_eta_comm`:
    the $5$-letter return morphism $\varphi$ and non-erasing block coding $\eta$ satisfying
    $\mu \circ \eta = \eta \circ \varphi$.
  - `Papers.arxiv_2609_20366.ySeq`, `Papers.arxiv_2609_20366.etaHom_applyInf_ySeq`,
    `Papers.arxiv_2609_20366.etaHom_blockEnd_eq_coreEnum`,
    `Papers.arxiv_2609_20366.coreEnum_succ_sub_eq_length_etaHom`,
    `Papers.arxiv_2609_20366.infSlice_muMorphism_fixedPoint_coreEnum`: identification of the fixed
    point $\mathbf y = \varphi^\omega(0)$, $\eta(\mathbf y) = \mu^\omega(0)$, the $\eta$-block
    boundaries $N_k$, and the slice identity $\mathbf x[N_k..N_{k+1}-1] = \eta(y_k)$.
- **Return displacements and Proposition 8**:
  - `Papers.arxiv_2609_20366.dVec`, `Papers.arxiv_2609_20366.dVecReal`,
    `Papers.arxiv_2609_20366.coreEnum_succ_sub_mem`,
    `Papers.arxiv_2609_20366.ternaryAuxPointInt_coreEnum_sub`,
    `Papers.arxiv_2609_20366.ternaryAuxPoint_coreEnum_sub`,
    `Papers.arxiv_2609_20366.returnStepIdx`, `Papers.arxiv_2609_20366.returnStepIdx_eq_ySeq`,
    `Papers.arxiv_2609_20366.ternaryAuxPointInt_coreEnum_sub_returnStepIdx`,
    `Papers.arxiv_2609_20366.ternaryAuxPoint_coreEnum_sub_returnStepIdx`: return step vectors
    $d_1, \dots, d_4$, gap membership $N_{k+1} - N_k \in \{2, 4, 6, 8\}$, exact displacement
    formula $R_{N_{k+1}} - R_{N_k} = 2 d_{(N_{k+1}-N_k)/2}$, and zero-based step index matching
    $y_k$.
- **Mod-$9$ transition table (Table 1)**:
  - `Papers.arxiv_2609_20366.coreEnum_mod_nine_transition`,
    `Papers.arxiv_2609_20366.mem_mod_nine_transitions_iff`: exact $13$-case classification and
    realizability of $(N_k \bmod 9, N_{k+1} \bmod 9, N_{k+1} - N_k)$.

## Source correspondence

- `shortversion9.tex`, Section 4 (second half): Proposition 8, return step vectors $d_r$,
  Table 1 (mod-$9$ transitions), $3$-uniform morphism $\mu$, return morphisms $\varphi$ and $\eta$,
  return block decomposition, and block displacements.
-/

@[expose] public section

namespace Papers.arxiv_2609_20366

/-! ### State Encoding and $3$-Uniform Morphism $\mu$ -/

/-- Encodes the four states $A = (1, 1)$, $B = (1, -1)$, $C = (-1, 1)$, $D = (-1, -1)$
as `0, 1, 2, 3 : Fin 4`. -/
def statePair (s : Fin 4) : ℤ × ℤ :=
  match s with
  | 0 => (1, 1)
  | 1 => (1, -1)
  | 2 => (-1, 1)
  | 3 => (-1, -1)

theorem statePair_def (s : Fin 4) :
    statePair s = match s with | 0 => (1, 1) | 1 => (1, -1) | 2 => (-1, 1) | 3 => (-1, -1) :=
  rfl

@[simp, grind =]
theorem statePair_zero : statePair 0 = (1, 1) := rfl

@[simp, grind =]
theorem statePair_one : statePair 1 = (1, -1) := rfl

@[simp, grind =]
theorem statePair_two : statePair 2 = (-1, 1) := rfl

@[simp, grind =]
theorem statePair_three : statePair 3 = (-1, -1) := rfl

/-- Decodes a pair in $\{1, -1\}^2$ back to `Fin 4` (`(1, 1) ↦ 0`, `(1, -1) ↦ 1`,
`(-1, 1) ↦ 2`, `(-1, -1) ↦ 3`). -/
def pairState (p : ℤ × ℤ) : Fin 4 :=
  if p.1 = 1 then (if p.2 = 1 then 0 else 1) else (if p.2 = 1 then 2 else 3)

theorem pairState_def (p : ℤ × ℤ) :
    pairState p = if p.1 = 1 then (if p.2 = 1 then 0 else 1) else (if p.2 = 1 then 2 else 3) :=
  rfl

@[simp, grind =]
theorem pairState_one_one : pairState (1, 1) = 0 := rfl

@[simp, grind =]
theorem pairState_one_neg_one : pairState (1, -1) = 1 := rfl

@[simp, grind =]
theorem pairState_neg_one_one : pairState (-1, 1) = 2 := rfl

@[simp, grind =]
theorem pairState_neg_one_neg_one : pairState (-1, -1) = 3 := rfl

@[simp, grind =]
theorem pairState_statePair (s : Fin 4) : pairState (statePair s) = s := by
  fin_cases s <;> rfl

/-- Roundtrip decoding on sign pairs `{(±1, ±1)}`. -/
theorem statePair_pairState {p : ℤ × ℤ} (hp1 : p.1 = 1 ∨ p.1 = -1) (hp2 : p.2 = 1 ∨ p.2 = -1) :
    statePair (pairState p) = p := by
  rcases p with ⟨x, y⟩
  rcases hp1 with hx | hx <;> rcases hp2 with hy | hy <;> simp_all [statePair_def, pairState_def]

/-- `statePair` is injective on `Fin 4`. -/
theorem statePair_injective : Function.Injective statePair := by
  intro s t h
  have h' := congrArg pairState h
  simpa only [pairState_statePair] using h'

@[simp]
theorem statePair_inj {s t : Fin 4} : statePair s = statePair t ↔ s = t :=
  statePair_injective.eq_iff

/-- Roundtrip decoding on the sign sequence pairs `(aSeq n, bSeq n)`. -/
@[simp, grind =]
theorem statePair_pairState_aSeq_bSeq (n : ℕ) :
    statePair (pairState (aSeq n, bSeq n)) = (aSeq n, bSeq n) :=
  statePair_pairState (aSeq_eq_one_or_neg_one n) (bSeq_eq_one_or_neg_one n)

/-- The $3$-uniform morphism $\mu$ on `{0, 1, 2, 3} : Fin 4` (`A, B, C, D`) given by
`0 ↦ 010`, `1 ↦ 232`, `2 ↦ 101`, `3 ↦ 323`. -/
def muMorphism : TauCeti.UniformMorphism 3 (Fin 4) where
  block s d :=
    match s with
    | 0 => if d = 1 then 1 else 0
    | 1 => if d = 1 then 3 else 2
    | 2 => if d = 1 then 0 else 1
    | 3 => if d = 1 then 2 else 3

theorem muMorphism_def (s : Fin 4) (d : Fin 3) :
    muMorphism.block s d =
      match s with
      | 0 => if d = 1 then 1 else 0
      | 1 => if d = 1 then 3 else 2
      | 2 => if d = 1 then 0 else 1
      | 3 => if d = 1 then 2 else 3 :=
  rfl

@[simp, grind =]
theorem muMorphism_wordBlock_zero : muMorphism.wordBlock 0 = [0, 1, 0] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  decide

@[simp, grind =]
theorem muMorphism_wordBlock_one : muMorphism.wordBlock 1 = [2, 3, 2] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  decide

@[simp, grind =]
theorem muMorphism_wordBlock_two : muMorphism.wordBlock 2 = [1, 0, 1] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  decide

@[simp, grind =]
theorem muMorphism_wordBlock_three : muMorphism.wordBlock 3 = [3, 2, 3] := by
  rw [TauCeti.UniformMorphism.wordBlock_def]
  decide

private def muWordHom : WordHom (Fin 4) (Fin 4) where
  map s :=
    match s with
    | 0 => [0, 1, 0]
    | 1 => [2, 3, 2]
    | 2 => [1, 0, 1]
    | 3 => [3, 2, 3]

private lemma ofUniform_muMorphism_eq : WordHom.ofUniform muMorphism = muWordHom := by
  ext s
  rw [WordHom.ofUniform_map]
  fin_cases s <;> simp [muWordHom]

/-- The morphism `muMorphism` is prolongable at `0` (`A`). -/
theorem isProlongable_muMorphism : muMorphism.IsProlongable 0 :=
  (TauCeti.UniformMorphism.isProlongable_iff muMorphism 0).mpr rfl

private lemma pairState_aSeq_bSeq_rec (n : ℕ) (d : Fin 3) :
    pairState (aSeq (3 * n + d), bSeq (3 * n + d)) =
      muMorphism.block (pairState (aSeq n, bSeq n)) d := by
  rw [aSeq_rec d.isLt, bSeq_rec d.isLt]
  rcases aSeq_eq_one_or_neg_one n with ha | ha <;>
    rcases bSeq_eq_one_or_neg_one n with hb | hb <;>
    fin_cases d <;>
    simp [ha, hb, muMorphism_def]

/-- The fixed point `muMorphism.fixedPoint 0` tracks `pairState (aSeq n, bSeq n)`. -/
theorem muMorphism_fixedPoint_eq_pairState (n : ℕ) :
    muMorphism.fixedPoint 0 n = pairState (aSeq n, bSeq n) := by
  have hseq : (fun k ↦ pairState (aSeq k, bSeq k)) = muMorphism.fixedPoint 0 :=
    (isProlongable_muMorphism.eq_fixedPoint_iff (by decide)).mpr
      ⟨by simp, pairState_aSeq_bSeq_rec⟩
  exact congrFun hseq.symm n

/-- Decoding `muMorphism.fixedPoint 0 n` via `statePair` recovers `(aSeq n, bSeq n)`. -/
theorem muMorphism_fixedPoint_eq (n : ℕ) :
    statePair (muMorphism.fixedPoint 0 n) = (aSeq n, bSeq n) := by
  rw [muMorphism_fixedPoint_eq_pairState, statePair_pairState_aSeq_bSeq]

/-- Occurrences of `0` (`A`) in `muMorphism.fixedPoint 0` coincide with membership in `coreSet`. -/
theorem muMorphism_fixedPoint_eq_zero_iff (n : ℕ) :
    muMorphism.fixedPoint 0 n = 0 ↔ n ∈ coreSet := by
  rw [← statePair_inj, statePair_zero, muMorphism_fixedPoint_eq, Prod.ext_iff, mem_coreSet_iff]

/-- `WordHom.ofUniform muMorphism` is primitive (every letter reaches all letters in $3$ steps). -/
theorem isPrimitive_muMorphism : (WordHom.ofUniform muMorphism).IsPrimitiveMorphism := by
  rw [ofUniform_muMorphism_eq]
  exact WordHom.isPrimitiveMorphism_of_stepLetters (m := 3) (by decide) (by decide)

/-! ### Return Morphisms $\varphi$ and $\eta$ -/

/-- The return-word morphism $\varphi$ on `Fin 5`:
`0 ↦ [0, 1]`, `1 ↦ [0, 0, 2, 0]`, `2 ↦ [0, 3, 4]`, `3 ↦ [0, 0, 2, 2, 4]`, `4 ↦ [0, 3, 2, 2, 0]`. -/
def phiMorphism : WordHom (Fin 5) (Fin 5) where
  map j :=
    match j with
    | 0 => [0, 1]
    | 1 => [0, 0, 2, 0]
    | 2 => [0, 3, 4]
    | 3 => [0, 0, 2, 2, 4]
    | 4 => [0, 3, 2, 2, 0]

theorem phiMorphism_def (j : Fin 5) :
    phiMorphism.map j =
      match j with
      | 0 => [0, 1]
      | 1 => [0, 0, 2, 0]
      | 2 => [0, 3, 4]
      | 3 => [0, 0, 2, 2, 4]
      | 4 => [0, 3, 2, 2, 0] :=
  rfl

@[simp, grind =] theorem phiMorphism_map_zero : phiMorphism.map 0 = [0, 1] := rfl
@[simp, grind =] theorem phiMorphism_map_one : phiMorphism.map 1 = [0, 0, 2, 0] := rfl
@[simp, grind =] theorem phiMorphism_map_two : phiMorphism.map 2 = [0, 3, 4] := rfl
@[simp, grind =] theorem phiMorphism_map_three : phiMorphism.map 3 = [0, 0, 2, 2, 4] := rfl
@[simp, grind =] theorem phiMorphism_map_four : phiMorphism.map 4 = [0, 3, 2, 2, 0] := rfl

/-- The return-block morphism $\eta : \mathrm{Fin}\ 5 \to (\mathrm{Fin}\ 4)^*$ encoding the five
return blocks of `0` (`A`) in `muMorphism.fixedPoint 0`. -/
def etaHom : WordHom (Fin 5) (Fin 4) where
  map j :=
    match j with
    | 0 => [0, 1]
    | 1 => [0, 2, 3, 2]
    | 2 => [0, 1, 3, 2, 3, 1]
    | 3 => [0, 2, 3, 2, 3, 2, 3, 1]
    | 4 => [0, 1, 3, 2, 3, 2, 3, 2]

theorem etaHom_def (j : Fin 5) :
    etaHom.map j =
      match j with
      | 0 => [0, 1]
      | 1 => [0, 2, 3, 2]
      | 2 => [0, 1, 3, 2, 3, 1]
      | 3 => [0, 2, 3, 2, 3, 2, 3, 1]
      | 4 => [0, 1, 3, 2, 3, 2, 3, 2] :=
  rfl

@[simp, grind =] theorem etaHom_map_zero : etaHom.map 0 = [0, 1] := rfl
@[simp, grind =] theorem etaHom_map_one : etaHom.map 1 = [0, 2, 3, 2] := rfl
@[simp, grind =] theorem etaHom_map_two : etaHom.map 2 = [0, 1, 3, 2, 3, 1] := rfl
@[simp, grind =] theorem etaHom_map_three : etaHom.map 3 = [0, 2, 3, 2, 3, 2, 3, 1] := rfl
@[simp, grind =] theorem etaHom_map_four : etaHom.map 4 = [0, 1, 3, 2, 3, 2, 3, 2] := rfl

/-- `phiMorphism` is strictly prolongable at `0`. -/
theorem isStrictlyProlongable_phiMorphism : phiMorphism.IsStrictlyProlongable 0 :=
  ⟨by rw [WordHom.isNonerasing_iff]; decide, [1], by decide, rfl⟩

/-- `etaHom` is non-erasing. -/
theorem isNonerasing_etaHom : etaHom.IsNonerasing := by
  rw [WordHom.isNonerasing_iff]
  decide

/-- `phiMorphism` is primitive (every letter reaches all five letters in $4$ steps). -/
theorem isPrimitive_phiMorphism : phiMorphism.IsPrimitiveMorphism :=
  WordHom.isPrimitiveMorphism_of_stepLetters (m := 4) (by decide) (by decide)

/-- The intertwining identity $\mu(\eta(j)) = \eta(\varphi(j))$ for all $j \in \mathrm{Fin}\ 5$. -/
theorem mu_eta_comm :
    ∀ j : Fin 5,
      (WordHom.ofUniform muMorphism).expand (etaHom.map j) = etaHom.expand (phiMorphism.map j) := by
  rw [ofUniform_muMorphism_eq]
  decide

/-- The unique right-infinite fixed point $\mathbf y = \varphi^\omega(0) : \mathbb{N} \to
\mathrm{Fin}\ 5$. -/
def ySeq : ℕ → Fin 5 :=
  phiMorphism.fixedPoint isStrictlyProlongable_phiMorphism

theorem ySeq_def : ySeq = phiMorphism.fixedPoint isStrictlyProlongable_phiMorphism := rfl

@[simp, grind =]
theorem ySeq_zero : ySeq 0 = 0 := by
  rw [ySeq_def, WordHom.fixedPoint_zero]

/-- Applying $\eta$ to $\mathbf y = \varphi^\omega(0)$ yields $\mu^\omega(0)$. -/
theorem etaHom_applyInf_ySeq :
    etaHom.applyInf isNonerasing_etaHom ySeq = muMorphism.fixedPoint 0 := by
  have hψ : (WordHom.ofUniform muMorphism).IsStrictlyProlongable 0 :=
    WordHom.ofUniform_isStrictlyProlongable (by decide) isProlongable_muMorphism
  have hinter := WordHom.applyInf_fixedPoint_of_comm etaHom
    isStrictlyProlongable_phiMorphism hψ isNonerasing_etaHom mu_eta_comm ⟨[1], rfl⟩
  rw [WordHom.fixedPoint_ofUniform_eq muMorphism 0 (by decide) isProlongable_muMorphism] at hinter
  exact hinter

private lemma etaHom_map_getElem_zero (j : Fin 5) :
    (etaHom.map j)[0]'(isNonerasing_etaHom j) = 0 := by
  fin_cases j <;> rfl

private lemma etaHom_map_getElem_ne_zero (j : Fin 5) {i : ℕ} (hi0 : 0 < i)
    (hi : i < (etaHom.map j).length) : (etaHom.map j)[i] ≠ 0 := by
  have hall : ∀ (a : Fin 5) (b : Fin 8), 0 < b.1 → (hb : b.1 < (etaHom.map a).length) →
      (etaHom.map a)[b.1]'hb ≠ 0 := by
    decide
  have hlen : ∀ a : Fin 5, (etaHom.map a).length ≤ 8 := by
    decide
  exact hall j ⟨i, hi.trans_le (hlen j)⟩ hi0 hi

private lemma mem_coreSet_iff_exists_etaHom_blockEnd (n : ℕ) :
    n ∈ coreSet ↔ ∃ k : ℕ, etaHom.blockEnd ySeq k = n := by
  rw [← muMorphism_fixedPoint_eq_zero_iff, ← etaHom_applyInf_ySeq]
  constructor
  · intro hn
    obtain ⟨k, i, hi, hni⟩ := WordHom.exists_blockEnd_add_eq isNonerasing_etaHom ySeq n
    rw [hni, WordHom.applyInf_blockEnd_add etaHom isNonerasing_etaHom ySeq k i hi] at hn
    by_cases hi0 : i = 0
    · exact ⟨k, by omega⟩
    · exfalso
      exact etaHom_map_getElem_ne_zero (ySeq k) (Nat.pos_of_ne_zero hi0) hi hn
  · rintro ⟨k, rfl⟩
    rw [WordHom.applyInf_blockEnd etaHom isNonerasing_etaHom ySeq k]
    exact etaHom_map_getElem_zero (ySeq k)

/-- The $\eta$-block boundaries `etaHom.blockEnd ySeq k` coincide with the core enumeration
`coreEnum k`. -/
theorem etaHom_blockEnd_eq_coreEnum (k : ℕ) : etaHom.blockEnd ySeq k = coreEnum k := by
  have hb_mono : StrictMono (etaHom.blockEnd ySeq) :=
    WordHom.blockEnd_strictMono isNonerasing_etaHom ySeq
  induction k with
  | zero => simp [WordHom.blockEnd_zero, coreEnum_zero]
  | succ k ih =>
    have hb_mem : etaHom.blockEnd ySeq (k + 1) ∈ coreSet :=
      (mem_coreSet_iff_exists_etaHom_blockEnd _).mpr ⟨k + 1, rfl⟩
    obtain ⟨m, hm⟩ := mem_coreSet_iff_exists_coreEnum.mp hb_mem
    have hk_lt_m : k < m := by
      apply coreEnum_strictMono.lt_iff_lt.mp
      rw [← ih, hm]
      exact hb_mono (Nat.lt_succ_self k)
    have hle1 : coreEnum (k + 1) ≤ etaHom.blockEnd ySeq (k + 1) := by
      rw [← hm]
      exact coreEnum_strictMono.monotone (Nat.succ_le_of_lt hk_lt_m)
    obtain ⟨j, hj⟩ := (mem_coreSet_iff_exists_etaHom_blockEnd (coreEnum (k + 1))).mp
      (coreEnum_mem (k + 1))
    have hk_lt_j : k < j := by
      apply hb_mono.lt_iff_lt.mp
      rw [ih, hj]
      exact coreEnum_strictMono (Nat.lt_succ_self k)
    have hle2 : etaHom.blockEnd ySeq (k + 1) ≤ coreEnum (k + 1) := by
      rw [← hj]
      exact hb_mono.monotone (Nat.succ_le_of_lt hk_lt_j)
    exact le_antisymm hle2 hle1

/-- The consecutive gap `coreEnum (k + 1) - coreEnum k` equals `|(etaHom.map (ySeq k))|`. -/
theorem coreEnum_succ_sub_eq_length_etaHom (k : ℕ) :
    coreEnum (k + 1) - coreEnum k = (etaHom.map (ySeq k)).length := by
  rw [← etaHom_blockEnd_eq_coreEnum (k + 1), ← etaHom_blockEnd_eq_coreEnum k,
    WordHom.blockEnd_succ]
  omega

/-- Each slice of `muMorphism.fixedPoint 0` between consecutive core indices `coreEnum k` and
`coreEnum (k + 1)` equals the return block `etaHom.map (ySeq k)`. -/
theorem infSlice_muMorphism_fixedPoint_coreEnum (k : ℕ) :
    List.infSlice (muMorphism.fixedPoint 0) (coreEnum k) (coreEnum (k + 1) - coreEnum k) =
      etaHom.map (ySeq k) := by
  rw [← etaHom_applyInf_ySeq, coreEnum_succ_sub_eq_length_etaHom k,
    ← etaHom_blockEnd_eq_coreEnum k]
  exact WordHom.infSlice_applyInf_block etaHom isNonerasing_etaHom ySeq k

/-! ### Return Displacements and Proposition 8 -/

/-- Return step displacement vector $d_r \in \mathbb{Z}^3$ for $r \in \{1, 2, 3, 4\}$
($0$ outside $\{1, 2, 3, 4\}$):
$d_1 = (1, 0, 1)$, $d_2 = (-1, 1, 2)$, $d_3 = (0, -1, 3)$, $d_4 = (-2, 0, 4)$. -/
def dVec (r : ℕ) : Fin 3 → ℤ :=
  match r with
  | 1 => ![1, 0, 1]
  | 2 => ![-1, 1, 2]
  | 3 => ![0, -1, 3]
  | 4 => ![-2, 0, 4]
  | _ => 0

theorem dVec_def (r : ℕ) :
    dVec r =
      match r with
      | 1 => ![1, 0, 1]
      | 2 => ![-1, 1, 2]
      | 3 => ![0, -1, 3]
      | 4 => ![-2, 0, 4]
      | _ => 0 :=
  rfl

@[simp, grind =] theorem dVec_one : dVec 1 = ![1, 0, 1] := rfl
@[simp, grind =] theorem dVec_two : dVec 2 = ![-1, 1, 2] := rfl
@[simp, grind =] theorem dVec_three : dVec 3 = ![0, -1, 3] := rfl
@[simp, grind =] theorem dVec_four : dVec 4 = ![-2, 0, 4] := rfl

/-- Real cast $d_r \in \mathbb{R}^3$ of `dVec r`. -/
def dVecReal (r : ℕ) : Fin 3 → ℝ := fun i ↦ (dVec r i : ℝ)

theorem dVecReal_def (r : ℕ) : dVecReal r = fun i ↦ (dVec r i : ℝ) := rfl

@[simp, grind =]
theorem dVecReal_apply (r : ℕ) (i : Fin 3) : dVecReal r i = (dVec r i : ℝ) := rfl

@[simp, grind =]
theorem dVecReal_one : dVecReal 1 = ![(1 : ℝ), 0, 1] := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem dVecReal_two : dVecReal 2 = ![(-1 : ℝ), 1, 2] := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem dVecReal_three : dVecReal 3 = ![(0 : ℝ), -1, 3] := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem dVecReal_four : dVecReal 4 = ![(-2 : ℝ), 0, 4] := by
  ext i; fin_cases i <;> simp

/-- Every consecutive gap $N_{k+1} - N_k$ belongs to $\{2, 4, 6, 8\}$. -/
theorem coreEnum_succ_sub_mem (k : ℕ) :
    coreEnum (k + 1) - coreEnum k ∈ ({2, 4, 6, 8} : Set ℕ) := by
  rw [coreEnum_succ_sub_eq_length_etaHom]
  generalize ySeq k = y
  fin_cases y <;> simp

private lemma sum_range_eq_list_sum_infSlice {α : Type*} (w : ℕ → α) (g : α → ℤ) (m ℓ : ℕ) :
    (∑ j ∈ Finset.range ℓ, g (w (m + j))) = ((List.infSlice w m ℓ).map g).sum := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    rw [Finset.sum_range_succ, ih, List.infSlice_succ, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]

private lemma XSeq_coreEnum_sub (k : ℕ) :
    XSeq (coreEnum (k + 1)) - XSeq (coreEnum k) =
      ((etaHom.map (ySeq k)).map (fun s ↦ (statePair s).1)).sum := by
  have hle : coreEnum k ≤ coreEnum (k + 1) := (coreEnum_strictMono (Nat.lt_succ_self k)).le
  have hadd : coreEnum k + (coreEnum (k + 1) - coreEnum k) = coreEnum (k + 1) :=
    Nat.add_sub_cancel' hle
  rw [← hadd, XSeq_def, XSeq_def, Finset.sum_range_add, add_sub_cancel_left]
  have ha : ∀ j, aSeq (coreEnum k + j) = (statePair (muMorphism.fixedPoint 0 (coreEnum k + j))).1 :=
    fun j ↦ (congrArg Prod.fst (muMorphism_fixedPoint_eq (coreEnum k + j))).symm
  simp_rw [ha]
  rw [sum_range_eq_list_sum_infSlice (muMorphism.fixedPoint 0) (fun s ↦ (statePair s).1),
    infSlice_muMorphism_fixedPoint_coreEnum]

private lemma YSeq_coreEnum_sub (k : ℕ) :
    YSeq (coreEnum (k + 1)) - YSeq (coreEnum k) =
      ((etaHom.map (ySeq k)).map (fun s ↦ (statePair s).2)).sum := by
  have hle : coreEnum k ≤ coreEnum (k + 1) := (coreEnum_strictMono (Nat.lt_succ_self k)).le
  have hadd : coreEnum k + (coreEnum (k + 1) - coreEnum k) = coreEnum (k + 1) :=
    Nat.add_sub_cancel' hle
  rw [← hadd, YSeq_def, YSeq_def, Finset.sum_range_add, add_sub_cancel_left]
  have hb : ∀ j, bSeq (coreEnum k + j) = (statePair (muMorphism.fixedPoint 0 (coreEnum k + j))).2 :=
    fun j ↦ (congrArg Prod.snd (muMorphism_fixedPoint_eq (coreEnum k + j))).symm
  simp_rw [hb]
  rw [sum_range_eq_list_sum_infSlice (muMorphism.fixedPoint 0) (fun s ↦ (statePair s).2),
    infSlice_muMorphism_fixedPoint_coreEnum]

/-- Integer displacement formula $R_{N_{k+1}} - R_{N_k} = 2 d_{(N_{k+1} - N_k)/2}$. -/
theorem ternaryAuxPointInt_coreEnum_sub (k : ℕ) :
    ternaryAuxPointInt (coreEnum (k + 1)) - ternaryAuxPointInt (coreEnum k) =
      2 • dVec ((coreEnum (k + 1) - coreEnum k) / 2) := by
  have hle : coreEnum k ≤ coreEnum (k + 1) := (coreEnum_strictMono (Nat.lt_succ_self k)).le
  have hlen := coreEnum_succ_sub_eq_length_etaHom k
  have hX := XSeq_coreEnum_sub k
  have hY := YSeq_coreEnum_sub k
  have hZ : (coreEnum (k + 1) : ℤ) - (coreEnum k : ℤ) = ((etaHom.map (ySeq k)).length : ℤ) := by
    rw [← hlen]
    exact_mod_cast (Int.ofNat_sub hle).symm
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hlen]
  generalize hy : ySeq k = y at hX hY hZ ⊢
  fin_cases y <;> fin_cases i <;>
    simp_all [ternaryAuxPointInt_zero, ternaryAuxPointInt_one, ternaryAuxPointInt_two]

/-- Real displacement formula $R_{N_{k+1}} - R_{N_k} = 2 d_{(N_{k+1} - N_k)/2}$
in $\mathbb{R}^3$. -/
theorem ternaryAuxPoint_coreEnum_sub (k : ℕ) :
    ternaryAuxPoint (coreEnum (k + 1)) - ternaryAuxPoint (coreEnum k) =
      (2 : ℝ) • dVecReal ((coreEnum (k + 1) - coreEnum k) / 2) := by
  ext i
  have hint := congrFun (ternaryAuxPointInt_coreEnum_sub k) i
  simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul,
    ternaryAuxPoint_eq_intCast, dVecReal_apply] at hint ⊢
  exact_mod_cast hint

/-- Zero-based return step label `(coreEnum (k + 1) - coreEnum k) / 2 - 1 : Fin 4` for the
$k$-th step of the $4$-dimensional walk. -/
noncomputable def returnStepIdx (k : ℕ) : Fin 4 :=
  ⟨(coreEnum (k + 1) - coreEnum k) / 2 - 1, by
    have hle := coreEnum_succ_sub_le_eight k
    omega⟩

theorem returnStepIdx_def (k : ℕ) :
    (returnStepIdx k : ℕ) = (coreEnum (k + 1) - coreEnum k) / 2 - 1 :=
  rfl

/-- `returnStepIdx k` matches `ySeq k` via `0 ↦ 0, 1 ↦ 1, 2 ↦ 2, 3 ↦ 3, 4 ↦ 3`. -/
theorem returnStepIdx_eq_ySeq (k : ℕ) :
    returnStepIdx k =
      match ySeq k with
      | 0 => 0
      | 1 => 1
      | 2 => 2
      | 3 => 3
      | 4 => 3 := by
  ext
  rw [returnStepIdx_def, coreEnum_succ_sub_eq_length_etaHom]
  generalize ySeq k = y
  fin_cases y <;> simp

/-- Recovering the gap $N_{k+1} - N_k$ from `returnStepIdx k`. -/
theorem two_mul_returnStepIdx_add_one (k : ℕ) :
    2 * ((returnStepIdx k : ℕ) + 1) = coreEnum (k + 1) - coreEnum k := by
  have hmem := coreEnum_succ_sub_mem k
  rw [returnStepIdx_def]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h <;> omega

/-- Recovering the half-gap $(N_{k+1} - N_k)/2$ from `returnStepIdx k`. -/
theorem coreEnum_succ_sub_div_two_eq (k : ℕ) :
    (coreEnum (k + 1) - coreEnum k) / 2 = (returnStepIdx k : ℕ) + 1 := by
  rw [← two_mul_returnStepIdx_add_one k]
  omega

/-- Integer displacement formula indexed by `returnStepIdx k`. -/
theorem ternaryAuxPointInt_coreEnum_sub_returnStepIdx (k : ℕ) :
    ternaryAuxPointInt (coreEnum (k + 1)) - ternaryAuxPointInt (coreEnum k) =
      2 • dVec ((returnStepIdx k : ℕ) + 1) := by
  rw [ternaryAuxPointInt_coreEnum_sub, coreEnum_succ_sub_div_two_eq]

/-- Real displacement formula indexed by `returnStepIdx k`. -/
theorem ternaryAuxPoint_coreEnum_sub_returnStepIdx (k : ℕ) :
    ternaryAuxPoint (coreEnum (k + 1)) - ternaryAuxPoint (coreEnum k) =
      (2 : ℝ) • dVecReal ((returnStepIdx k : ℕ) + 1) := by
  rw [ternaryAuxPoint_coreEnum_sub, coreEnum_succ_sub_div_two_eq]

/-! ### Mod-$9$ Transition Table -/

private lemma nine_mul_add_mem_coreSet_iff {q r : ℕ} (hr : r < 9) :
    9 * q + r ∈ coreSet ↔ aSeq q = aSeq r ∧ bSeq q = bSeq r := by
  rw [mem_coreSet_iff, aSeq_base9 hr, bSeq_base9 hr]
  rcases aSeq_eq_one_or_neg_one q with h1 | h1 <;>
    rcases bSeq_eq_one_or_neg_one q with h2 | h2 <;>
    rcases aSeq_eq_one_or_neg_one r with h3 | h3 <;>
    rcases bSeq_eq_one_or_neg_one r with h4 | h4 <;>
    simp [h1, h2, h3, h4]

private def signFin (z : ℤ) : Fin 2 := if z = 1 then 1 else 0

private def finSign (b : Fin 2) : ℤ := if b = 1 then 1 else -1

private lemma finSign_signFin {z : ℤ} (hz : z = 1 ∨ z = -1) : finSign (signFin z) = z := by
  rcases hz with rfl | rfl <;> rfl

private def modNineTransitionsList : List (ℕ × ℕ × ℕ) :=
  [(0, 2, 2), (3, 5, 2), (6, 8, 2), (7, 0, 2), (8, 1, 2),
   (2, 6, 4), (5, 0, 4), (8, 3, 4),
   (1, 7, 6), (4, 1, 6), (7, 4, 6),
   (4, 3, 8), (5, 4, 8)]

private def nextBlockStep (sa sb sa1 sb1 : Fin 2) (r d : ℕ) : Bool :=
  if r + d < 9 then
    decide (finSign sa = aSeq (r + d) ∧ finSign sb = bSeq (r + d))
  else
    decide (finSign sa1 = aSeq (r + d - 9) ∧ finSign sb1 = bSeq (r + d - 9))

private def oppParityBit (sa sb sa1 : Fin 2) : Fin 2 :=
  if sa == sb then (1 - sa1) else sa1

private def modNineRowOk (sa sb sa1 : Fin 2) (r : Fin 9) : Bool :=
  !(finSign sa == aSeq r.1 && finSign sb == bSeq r.1) ||
    [2, 4, 6, 8].any fun d ↦
      nextBlockStep sa sb sa1 (oppParityBit sa sb sa1) r.1 d &&
        ((List.range d).all fun d' ↦
          d' == 0 || !nextBlockStep sa sb sa1 (oppParityBit sa sb sa1) r.1 d') &&
        modNineTransitionsList.contains (r.1, (r.1 + d) % 9, d)

private def modNineAllOk : Bool :=
  (List.finRange 2).all fun sa ↦
    (List.finRange 2).all fun sb ↦
      (List.finRange 2).all fun sa1 ↦
        (List.finRange 9).all fun r ↦
          modNineRowOk sa sb sa1 r

private lemma modNineAllOk_eq_true : modNineAllOk = true := by
  decide

private lemma modNine_table_decide (sa sb sa1 : Fin 2) (r : Fin 9)
    (hsa : finSign sa = aSeq r.1) (hsb : finSign sb = bSeq r.1) :
    ∃ d ∈ ([2, 4, 6, 8] : List ℕ),
      nextBlockStep sa sb sa1 (oppParityBit sa sb sa1) r.1 d = true ∧
      (∀ d' ∈ List.range d, 0 < d' →
        nextBlockStep sa sb sa1 (oppParityBit sa sb sa1) r.1 d' = false) ∧
      (r.1, (r.1 + d) % 9, d) ∈ modNineTransitionsList := by
  have hall := modNineAllOk_eq_true
  simp only [modNineAllOk, List.all_eq_true, List.mem_finRange, true_implies] at hall
  have hrow := hall sa sb sa1 r
  simp only [modNineRowOk, hsa, hsb, beq_self_eq_true, Bool.and_self, Bool.not_true,
    Bool.false_or, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq] at hrow
  rcases hrow with ⟨d, hd_mem, ⟨hd_true, hd_min⟩, htrans⟩
  refine ⟨d, hd_mem, hd_true, fun d' hd'_mem hd'_pos ↦ ?_, htrans⟩
  rcases hd_min d' hd'_mem with h0 | hfalse
  · omega
  · exact hfalse

private lemma nextBlockStep_eq_true_iff (q : ℕ) {r d : ℕ} (hr : r < 9) (hd : d ≤ 8) :
    nextBlockStep (signFin (aSeq q)) (signFin (bSeq q))
      (signFin (aSeq (q + 1))) (signFin (bSeq (q + 1))) r d = true ↔
      9 * q + r + d ∈ coreSet := by
  have haq := finSign_signFin (aSeq_eq_one_or_neg_one q)
  have hbq := finSign_signFin (bSeq_eq_one_or_neg_one q)
  have haq1 := finSign_signFin (aSeq_eq_one_or_neg_one (q + 1))
  have hbq1 := finSign_signFin (bSeq_eq_one_or_neg_one (q + 1))
  by_cases hrd : r + d < 9
  · have hrew : 9 * q + r + d = 9 * q + (r + d) := by omega
    rw [nextBlockStep]
    simp only [hrd, ↓reduceIte, decide_eq_true_eq, haq, hbq, hrew,
      nine_mul_add_mem_coreSet_iff hrd]
  · have hrd' : r + d - 9 < 9 := by omega
    have hrew : 9 * q + r + d = 9 * (q + 1) + (r + d - 9) := by omega
    rw [nextBlockStep]
    simp only [hrd, ↓reduceIte, decide_eq_true_eq, haq1, hbq1, hrew,
      nine_mul_add_mem_coreSet_iff hrd']

private lemma signFin_bSeq_succ (q : ℕ) :
    signFin (bSeq (q + 1)) =
      oppParityBit (signFin (aSeq q)) (signFin (bSeq q)) (signFin (aSeq (q + 1))) := by
  have hpar : aSeq (q + 1) * bSeq (q + 1) = -(aSeq q * bSeq q) := by
    rw [aSeq_mul_bSeq, aSeq_mul_bSeq, pow_succ]
    ring
  rcases aSeq_eq_one_or_neg_one q with ha | ha <;>
    rcases bSeq_eq_one_or_neg_one q with hb | hb <;>
    rcases aSeq_eq_one_or_neg_one (q + 1) with ha1 | ha1 <;>
    rcases bSeq_eq_one_or_neg_one (q + 1) with hb1 | hb1 <;>
    simp_all [signFin, oppParityBit]

/-- Every transition $(N_k \bmod 9, N_{k+1} \bmod 9, N_{k+1} - N_k)$ between consecutive
elements of `coreEnum` belongs to the thirteen-entry mod-$9$ transition table. -/
theorem coreEnum_mod_nine_transition (k : ℕ) :
    (coreEnum k % 9, coreEnum (k + 1) % 9, coreEnum (k + 1) - coreEnum k) ∈
      ({(0, 2, 2), (3, 5, 2), (6, 8, 2), (7, 0, 2), (8, 1, 2),
        (2, 6, 4), (5, 0, 4), (8, 3, 4),
        (1, 7, 6), (4, 1, 6), (7, 4, 6),
        (4, 3, 8), (5, 4, 8)} : Set (ℕ × ℕ × ℕ)) := by
  let n := coreEnum k
  let q := n / 9
  let r := n % 9
  have hr : r < 9 := Nat.mod_lt n (by decide)
  have hn : 9 * q + r = n := Nat.div_add_mod n 9
  have hcore : 9 * q + r ∈ coreSet := by rw [hn]; exact coreEnum_mem k
  have hqr := (nine_mul_add_mem_coreSet_iff hr).mp hcore
  have hsa : finSign (signFin (aSeq q)) = aSeq r := by
    rw [finSign_signFin (aSeq_eq_one_or_neg_one q), hqr.1]
  have hsb : finSign (signFin (bSeq q)) = bSeq r := by
    rw [finSign_signFin (bSeq_eq_one_or_neg_one q), hqr.2]
  obtain ⟨d, hd_mem, hd_true, hd_min, htrans⟩ :=
    modNine_table_decide (signFin (aSeq q)) (signFin (bSeq q)) (signFin (aSeq (q + 1)))
      ⟨r, hr⟩ hsa hsb
  rw [← signFin_bSeq_succ q] at hd_true hd_min
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_mem
  have hd_pos : 0 < d := by rcases hd_mem with rfl | rfl | rfl | rfl <;> decide
  have hd_le : d ≤ 8 := by rcases hd_mem with rfl | rfl | rfl | rfl <;> decide
  have hnd_mem : n + d ∈ coreSet := by
    rw [← hn]
    exact (nextBlockStep_eq_true_iff q hr hd_le).mp hd_true
  have hsucc_le : coreEnum (k + 1) ≤ n + d := by
    obtain ⟨m, hm⟩ := mem_coreSet_iff_exists_coreEnum.mp hnd_mem
    have hkm : k < m := by
      apply coreEnum_strictMono.lt_iff_lt.mp
      rw [hm]
      change n < n + d
      omega
    rw [← hm]
    exact coreEnum_strictMono.monotone (Nat.succ_le_of_lt hkm)
  have hn_lt_succ : n < coreEnum (k + 1) := coreEnum_strictMono (Nat.lt_succ_self k)
  have hsucc_eq : coreEnum (k + 1) = n + d := by
    by_contra hne
    have hlt : coreEnum (k + 1) < n + d := lt_of_le_of_ne hsucc_le hne
    let d' := coreEnum (k + 1) - n
    have hd'_pos : 0 < d' := by omega
    have hd'_lt : d' < d := by omega
    have hd'_le : d' ≤ 8 := by omega
    have hmem' : 9 * q + r + d' ∈ coreSet := by
      have heq : 9 * q + r + d' = coreEnum (k + 1) := by omega
      rw [heq]
      exact coreEnum_mem (k + 1)
    have htrue' := (nextBlockStep_eq_true_iff q hr hd'_le).mpr hmem'
    have hfalse' := hd_min d' (List.mem_range.mpr hd'_lt) hd'_pos
    rw [htrue'] at hfalse'
    exact Bool.noConfusion hfalse'
  have hmod_succ : coreEnum (k + 1) % 9 = (r + d) % 9 := by
    rw [hsucc_eq, ← hn, add_assoc, Nat.mul_add_mod]
  have hsub_eq : coreEnum (k + 1) - coreEnum k = d := by
    change coreEnum (k + 1) - n = d
    omega
  change (r, coreEnum (k + 1) % 9, coreEnum (k + 1) - coreEnum k) ∈ _
  rw [hmod_succ, hsub_eq]
  simpa only [modNineTransitionsList, List.mem_cons, List.not_mem_nil, or_false,
    Set.mem_insert_iff, Set.mem_singleton_iff] using htrans

private def isCoreBool (n : ℕ) : Bool :=
  aSeq n == 1 && bSeq n == 1

private lemma isCoreBool_eq_true_iff (n : ℕ) : isCoreBool n = true ↔ n ∈ coreSet := by
  simp [isCoreBool, mem_coreSet_iff]

private def modNineWitnesses : List (ℕ × ℕ) :=
  [(0, 2), (30, 2), (6, 2), (16, 2), (8, 2),
   (2, 4), (50, 4), (26, 4),
   (10, 6), (130, 6), (106, 6),
   (40, 8), (32, 8)]

private def modNineWitnessesOk : Bool :=
  modNineTransitionsList.all fun t ↦
    modNineWitnesses.any fun p ↦
      isCoreBool p.1 && isCoreBool (p.1 + p.2) &&
        ((List.range p.2).all fun d' ↦ d' == 0 || !isCoreBool (p.1 + d')) &&
        ((p.1 % 9, (p.1 + p.2) % 9, p.2) == t)

private lemma modNineWitnessesOk_eq_true : modNineWitnessesOk = true := by
  decide

private lemma exists_coreEnum_of_step {n d : ℕ} (hd0 : 0 < d) (hn : n ∈ coreSet)
    (hnd : n + d ∈ coreSet) (hmin : ∀ d' < d, 0 < d' → n + d' ∉ coreSet) :
    ∃ k : ℕ, coreEnum k = n ∧ coreEnum (k + 1) = n + d := by
  obtain ⟨k, hk⟩ := mem_coreSet_iff_exists_coreEnum.mp hn
  refine ⟨k, hk, ?_⟩
  obtain ⟨m, hm⟩ := mem_coreSet_iff_exists_coreEnum.mp hnd
  have hkm : k < m := by
    apply coreEnum_strictMono.lt_iff_lt.mp
    rw [hk, hm]
    omega
  have hle : coreEnum (k + 1) ≤ n + d := by
    rw [← hm]
    exact coreEnum_strictMono.monotone (Nat.succ_le_of_lt hkm)
  have hlt : n < coreEnum (k + 1) := by
    rw [← hk]
    exact coreEnum_strictMono (Nat.lt_succ_self k)
  by_contra hne
  have hlt' : coreEnum (k + 1) < n + d := lt_of_le_of_ne hle hne
  have hmem := coreEnum_mem (k + 1)
  have heq : n + (coreEnum (k + 1) - n) = coreEnum (k + 1) := by omega
  rw [← heq] at hmem
  exact hmin (coreEnum (k + 1) - n) (by omega) (by omega) hmem

/-- Exact characterization of the mod-$9$ transition table: a triple `(r, s, d)` occurs as
`(coreEnum k % 9, coreEnum (k + 1) % 9, coreEnum (k + 1) - coreEnum k)` for some `k` if and
only if it belongs to the thirteen-entry transition set. -/
theorem mem_mod_nine_transitions_iff (t : ℕ × ℕ × ℕ) :
    t ∈ ({(0, 2, 2), (3, 5, 2), (6, 8, 2), (7, 0, 2), (8, 1, 2),
          (2, 6, 4), (5, 0, 4), (8, 3, 4),
          (1, 7, 6), (4, 1, 6), (7, 4, 6),
          (4, 3, 8), (5, 4, 8)} : Set (ℕ × ℕ × ℕ)) ↔
      ∃ k : ℕ, (coreEnum k % 9, coreEnum (k + 1) % 9, coreEnum (k + 1) - coreEnum k) = t := by
  constructor
  · intro ht
    have ht_list : t ∈ modNineTransitionsList := by
      simpa only [modNineTransitionsList, List.mem_cons, List.not_mem_nil, or_false,
        Set.mem_insert_iff, Set.mem_singleton_iff] using ht
    have hall := modNineWitnessesOk_eq_true
    rw [modNineWitnessesOk, List.all_eq_true] at hall
    have hrow := hall t ht_list
    simp only [List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      beq_iff_eq, Bool.not_eq_true', List.mem_range] at hrow
    rcases hrow with ⟨⟨n, d⟩, _, ⟨⟨⟨hn, hnd⟩, hmin⟩, hteq⟩⟩
    have hn' : n ∈ coreSet := (isCoreBool_eq_true_iff n).mp hn
    have hnd' : n + d ∈ coreSet := (isCoreBool_eq_true_iff (n + d)).mp hnd
    have hpos : ∀ x ∈ modNineTransitionsList, 0 < x.2.2 := by decide
    have hd0 : 0 < d := by
      have htpos := hpos t ht_list
      have hdeq : d = t.2.2 := congrArg (fun x : ℕ × ℕ × ℕ ↦ x.2.2) hteq
      omega
    have hmin' : ∀ d' < d, 0 < d' → n + d' ∉ coreSet := by
      intro d' hd'lt hd'pos hmem
      rcases hmin d' hd'lt with h0 | hfalse
      · omega
      · have htrue := (isCoreBool_eq_true_iff (n + d')).mpr hmem
        change isCoreBool (n + d') = false at hfalse
        rw [htrue] at hfalse
        exact Bool.noConfusion hfalse
    obtain ⟨k, hk1, hk2⟩ := exists_coreEnum_of_step hd0 hn' hnd' hmin'
    refine ⟨k, ?_⟩
    rw [hk1, hk2, Nat.add_sub_cancel_left]
    exact hteq
  · rintro ⟨k, rfl⟩
    exact coreEnum_mod_nine_transition k

end Papers.arxiv_2609_20366
