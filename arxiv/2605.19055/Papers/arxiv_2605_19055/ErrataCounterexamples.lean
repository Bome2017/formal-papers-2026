module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   Bart M. P. Jansen, Victor Lagerkvist, and Magnus Wahlström, "Super-linear Lower Bounds for CSP
   Non-Redundancy via Shrinking Instances", arXiv:2605.19055 (v2),
   https://arxiv.org/abs/2605.19055. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19055.Defs
public import Papers.arxiv_2605_19055.Shrinking
public import Papers.arxiv_2605_19055.GirthAndBoxProduct
public import Papers.arxiv_2605_19055.BoolBCK
public import Papers.arxiv_2605_19055.CatalanNonBoolean

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2605.19055v2`

Compiling Lean 4 counterexamples on genuine carriers for the six mathematical and typographical
statement discrepancies documented in `Papers/arxiv-2605.19055/README.md`
(`## Formalization Notes`).

## Main declarations

- `erratum_prop26_single_coord_insufficient`: disproof of the single-coordinate characterization
  of $\mathcal{I}$-substructures in Proposition 2.6 (`\label{prop:projection-compact}`) when
  $Q \subsetneq D_1^{r_1}$.
- `erratum_appA_sat_membership_slip`, `erratum_appA_sat_single_coord_insufficient`: disproofs of
  the literal membership clause ($q' \notin P_1$ instead of $q' \notin P_2$) and single-coordinate
  locality clause in Appendix A (`\label{app:sat}`) when $Q_1 \subsetneq D_1^{r_1}$.
- `erratum_thm35_constant_seq_counterexample`: disproof of the verbatim `v2` Theorem 3.5
  (`\label{thm:shrink-lb}`) via a constant $1$-edge sequence for $\mathrm{EQ}$, showing that
  condition (2) ($1 \le |E_{i+1}| / |E_i| \le C_2$) without $|E_i| \to \infty$ fails even with
  $(C_1 |E_i|^\varepsilon, \mathcal{I})$-shrinking.
- `erratum_rpow_neg_lt_one`, `erratum_lem44_r1_s1_upper_factor_fails`: shows that
  $C_1 m^{-\varepsilon} < 1$ for large $m$ (violating $1 \le \lambda$ in Definition 3.1 for the
  $O(|E|^{-1/4})$- and $O(|E|^{-1/6})$-shrinking phrasing in the proofs of Lemmas 4.4–4.5), and
  that on the $p^4$-edge affine-plane instance of Lemma 4.4 (`\label{lem:R1S1}`), $2 m^{1/4}$
  fails as a shrinking lower bound (confirming that $\lambda = \Omega(m^{1/4})$ is a lower
  bound rather than an upper bound $O(m^{1/4})$), alongside
  `erratum_diagPartite_r1_s1_one_shrinking` and `erratum_diagPartite_r2_s2_one_shrinking`.
- `sigma6Verbatim`, `erratum_sigma6Verbatim_not_injective`,
  `erratum_sigma6Verbatim_not_surjective`, `erratum_sigma6Verbatim_not_mem_proj_boolBCKp`:
  disproofs showing that the tabulated map $\sigma_6$ in Lemma 4.7 (`\label{lem:J-sym}`) is not
  a bijection $J_6 \to J_2$ and maps $\pi_{J_2}(t^{(23)})$ outside $\pi_{J_6}(\mathrm{BoolBCK}^+)$.
- `erratum_thmC1_unscaled_fails_at_two`: disproof of the unscaled inequality
  $\mathrm{NRD}(\pi_{[4]}\mathrm{Cat}_5 \mid \pi_{[4]}\mathrm{Cat}_5^+, n) \ge n^{6/5}$ in
  Theorem C.1 (`\label{thm:cat5}`).
- `erratum_lemC4_C5_size_three_trivial`, `sigmaLemC5Verbatim`,
  `erratum_lemC5_verbatim_not_mem_q2_001`, `erratum_lemC5_verbatim_not_mem_q2_010`,
  `erratum_lemC5_verbatim_violates_I1_locality`: disproofs showing that $3$-element subsets of $[3]$
  equal $[3]$ (giving no projection shrinkage) in Lemmas C.4–C.5 (`\label{lem:P1Q1}`,
  `\label{lem:P2Q2}`), and that the printed lookup table in Lemma C.5 outputs tuples outside $Q_2$
  and violates $I_1$-locality.

## Source correspondence

- `\label{prop:projection-compact}` (Section 2, Proposition 2.6, `ipec26-full.tex:627-643`):
  `erratum_prop26_single_coord_insufficient`
- `\label{app:sat}` (Appendix A, `ipec26-full.tex:1063-1079`): `erratum_appA_sat_membership_slip`,
  `erratum_appA_sat_single_coord_insufficient`
- `\label{thm:shrink-lb}` (Section 3, Theorem 3.5, `ipec26-full.tex:729-737`):
  `erratum_thm35_constant_seq_counterexample`
- `\label{lem:R1S1}`, `\label{lem:R2S2}` (Section 4.1, Lemmas 4.4–4.5,
  `ipec26-full.tex:821-848`): `erratum_rpow_neg_lt_one`, `erratum_lem44_r1_s1_upper_factor_fails`
- `\label{lem:J-sym}` (Section 4.2, Lemma 4.7, `ipec26-full.tex:924`): `sigma6VerbatimRaw`,
  `sigma6Verbatim`, `erratum_sigma6Verbatim_not_injective`,
  `erratum_sigma6Verbatim_not_surjective`, `erratum_sigma6Verbatim_not_mem_proj_boolBCKp`
- `\label{thm:cat5}` (Appendix C, Theorem C.1, `ipec26-full.tex:1170-1172`):
  `erratum_thmC1_unscaled_fails_at_two`
- `\label{lem:P1Q1}`, `\label{lem:P2Q2}` (Appendix C, Lemmas C.4–C.5,
  `ipec26-full.tex:1222-1288`): `erratum_lemC4_C5_size_three_trivial`, `sigmaLemC5Verbatim`,
  `erratum_lemC5_verbatim_not_mem_q2_001`, `erratum_lemC5_verbatim_not_mem_q2_010`,
  `erratum_lemC5_verbatim_violates_I1_locality`

## Formalization notes

Each declaration in this module formalizes a concrete counterexample on canonical carriers to one
of the six source statement discrepancies in `arXiv:2605.19055v2` (`ipec26-full.tex`) catalogued
in `Papers/arxiv-2605.19055/README.md`.
-/

public section

namespace Papers.arxiv_2605_19055

/-! ### 1. Proposition 2.6 (`\label{prop:projection-compact}`, `ipec26-full.tex:627-643`)
and Appendix A (`\label{app:sat}`, `ipec26-full.tex:1063-1079`) -/

/-- For nonempty predicates `P = {![0, 0]} ⊂ Q = {![0, 0], ![1, 1]}` and
`R = {![0]} ⊂ S = {![0], ![1]}` with `I _ = ∅`, the map `Σ(0,0) = 0, Σ(1,1) = 1` separates `P`
from `Q \ P` and satisfies single-coordinate agreement vacuously on `Q`, yet
`IsSubstructure P Q R S I` is false. -/
theorem erratum_prop26_single_coord_insufficient :
    let P : Set (Fin 2 → Fin 2) := {![0, 0]}
    let Q : Set (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
    let R : Set (Fin 1 → Fin 2) := {![0]}
    let S : Set (Fin 1 → Fin 2) := {![0], ![1]}
    let I : Fin 1 → Finset (Fin 2) := fun _ ↦ ∅
    P.Nonempty ∧ P ⊂ Q ∧ Q ⊂ Set.univ ∧ R.Nonempty ∧ R ⊂ S ∧
      (∃ f : Q → S,
        (∀ x : Q, x.1 ∈ P → (f x).1 ∈ R) ∧
        (∀ x : Q, x.1 ∉ P → (f x).1 ∉ R) ∧
        (∀ (i : Fin 2) (j : Fin 1) (x y : Q),
          i ∉ I j → (∀ k, k ≠ i → x.1 k = y.1 k) → (f x).1 j = (f y).1 j)) ∧
      ¬ IsSubstructure P Q R S I := by
  intro P Q R S I
  have hP_ne : P.Nonempty := ⟨![0, 0], rfl⟩
  have hPQ : P ⊂ Q := by
    refine ⟨fun x hx ↦ Or.inl hx, fun hsub ↦ ?_⟩
    have h11 : (![1, 1] : Fin 2 → Fin 2) = ![0, 0] := hsub (Or.inr rfl)
    exact absurd (congr_fun h11 0) (by decide)
  have hQ_univ : Q ⊂ Set.univ := by
    refine ⟨Set.subset_univ Q, fun hsub ↦ ?_⟩
    rcases hsub (Set.mem_univ (![0, 1] : Fin 2 → Fin 2)) with h0 | h1
    · exact absurd (congr_fun h0 1) (by decide)
    · exact absurd (congr_fun h1 0) (by decide)
  have hR_ne : R.Nonempty := ⟨![0], rfl⟩
  have hRS : R ⊂ S := by
    refine ⟨fun x hx ↦ Or.inl hx, fun hsub ↦ ?_⟩
    have h1 : (![1] : Fin 1 → Fin 2) = ![0] := hsub (Or.inr rfl)
    exact absurd (congr_fun h1 0) (by decide)
  let f : Q → S := fun x ↦ if x.1 0 = 0 then ⟨![0], Or.inl rfl⟩ else ⟨![1], Or.inr rfl⟩
  have hf_witness :
      ∃ f : Q → S,
        (∀ x : Q, x.1 ∈ P → (f x).1 ∈ R) ∧
        (∀ x : Q, x.1 ∉ P → (f x).1 ∉ R) ∧
        (∀ (i : Fin 2) (j : Fin 1) (x y : Q),
          i ∉ I j → (∀ k, k ≠ i → x.1 k = y.1 k) → (f x).1 j = (f y).1 j) := by
    refine ⟨f, fun x hx ↦ ?_, fun x hx ↦ ?_, fun i j x y _ hdiff ↦ ?_⟩
    · have hx0 : x.1 = ![0, 0] := hx
      simp [f, hx0, R]
    · have hx1 : x.1 = ![1, 1] := (x.2).resolve_left hx
      intro hmem
      have h0 : (f x).1 = ![0] := hmem
      simp only [f, hx1, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte] at h0
      exact absurd (congr_fun h0 0) (by decide)
    · have hxy : x.1 = y.1 := by
        rcases x.2 with hx0 | hx1 <;> rcases y.2 with hy0 | hy1
        · exact hx0.trans hy0.symm
        · exfalso
          fin_cases i
          · exact absurd (hdiff 1 (by decide)) (by rw [hx0, hy1]; decide)
          · exact absurd (hdiff 0 (by decide)) (by rw [hx0, hy1]; decide)
        · exfalso
          fin_cases i
          · exact absurd (hdiff 1 (by decide)) (by rw [hx1, hy0]; decide)
          · exact absurd (hdiff 0 (by decide)) (by rw [hx1, hy0]; decide)
        · exact hx1.trans hy1.symm
      have hsub : x = y := Subtype.ext hxy
      rw [hsub]
  have hnot_sub : ¬ IsSubstructure P Q R S I := by
    rw [isSubstructure_def]
    rintro ⟨g, hgP, hgQP⟩
    have h0 : (fun j : Fin 1 ↦ g j (projTuple (I j) ![0, 0])) ∈ R := hgP ![0, 0] rfl
    have h1 : (fun j : Fin 1 ↦ g j (projTuple (I j) ![1, 1])) ∈ S \ R :=
      hgQP ![1, 1] ⟨Or.inr rfl, fun h ↦ absurd (congr_fun h 0) (by decide)⟩
    have hproj : projTuple (I ⟨0, by decide⟩) (![0, 0] : Fin 2 → Fin 2) =
        projTuple (I ⟨0, by decide⟩) (![1, 1] : Fin 2 → Fin 2) :=
      funext fun u ↦ False.elim (Finset.notMem_empty u.1 u.2)
    have heq : (fun j : Fin 1 ↦ g j (projTuple (I j) ![0, 0])) =
        (fun j : Fin 1 ↦ g j (projTuple (I j) ![1, 1])) :=
      funext fun j ↦ match j with
        | ⟨0, _⟩ => congrArg (g 0) hproj
    exact h1.2 (heq ▸ h0)
  exact ⟨hP_ne, hPQ, hQ_univ, hR_ne, hRS, hf_witness, hnot_sub⟩

/-- For `P₁ = {![0]}`, `P₂ = {![1]}`, and `Q = Set.univ`, the identity assignment
`y q q' = decide (q' = q)` satisfies the same-predicate membership clause `q ∈ P₁ ↔ q' ∈ P₁`
yet maps `![0] ∈ P₁` outside `P₂`. -/
theorem erratum_appA_sat_membership_slip :
    let P₁ : Set (Fin 1 → Fin 2) := {![0]}
    let P₂ : Set (Fin 1 → Fin 2) := {![1]}
    let Q : Set (Fin 1 → Fin 2) := Set.univ
    let x : Q → Fin 1 → Fin 2 → Bool := fun q j d ↦ decide (d = q.1 j)
    let y : Q → Q → Bool := fun q q' ↦ decide (q' = q)
    (∀ q : Q, ∃ q' : Q, y q q' = true) ∧
    (∀ (q q' : Q) (j : Fin 1) (d : Fin 2), y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
    (∀ (q q' : Q), y q q' = true → (q.1 ∈ P₁ ↔ q'.1 ∈ P₁)) ∧
    ∃ q : Q, ∃ q' : Q, y q q' = true ∧ q.1 ∈ P₁ ∧ q'.1 ∉ P₂ := by
  intro P₁ P₂ Q x y
  refine ⟨fun q ↦ ⟨q, by simp [y]⟩, fun q q' j d hy ↦ ?_, fun q q' hy ↦ ?_,
    ⟨![0], Set.mem_univ _⟩, ⟨![0], Set.mem_univ _⟩, by simp [y], rfl, fun h ↦ ?_⟩
  · obtain rfl := of_decide_eq_true hy; simp [x]
  · obtain rfl := of_decide_eq_true hy; rfl
  · exact absurd (congr_fun h 0) (by decide)

/-- Single-coordinate SAT locality is satisfiable on `Q = {![0, 0], ![1, 1]} ⊂ Set.univ` even
when `IsSubstructure P Q R S I` is false. -/
theorem erratum_appA_sat_single_coord_insufficient :
    let P : Set (Fin 2 → Fin 2) := {![0, 0]}
    let Q : Set (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
    let R : Set (Fin 1 → Fin 2) := {![0]}
    let S : Set (Fin 1 → Fin 2) := {![0], ![1]}
    let I : Fin 1 → Finset (Fin 2) := fun _ ↦ ∅
    (∃ (x : Q → Fin 1 → Fin 2 → Bool) (y : Q → S → Bool),
      (∀ q : Q, ∃ q' : S, y q q' = true) ∧
      (∀ (q : Q) (q' : S) (j : Fin 1) (d : Fin 2),
        y q q' = true → (x q j d = true ↔ d = q'.1 j)) ∧
      (∀ (q : Q) (q' : S), y q q' = true → (q.1 ∈ P ↔ q'.1 ∈ R)) ∧
      (∀ (i : Fin 2) (j : Fin 1) (q₁ q₂ : Q) (d : Fin 2),
        i ∉ I j → (∀ k, k ≠ i → q₁.1 k = q₂.1 k) → x q₁ j d = x q₂ j d)) ∧
    ¬ IsSubstructure P Q R S I := by
  intro P Q R S I
  obtain ⟨_, _, _, _, _, ⟨f, hfP, hfnotP, hsingle⟩, hnot_sub⟩ :=
    erratum_prop26_single_coord_insufficient
  let x : Q → Fin 1 → Fin 2 → Bool := fun q j d ↦ decide (d = (f q).1 j)
  let y : Q → S → Bool := fun q q' ↦ decide (q' = f q)
  refine ⟨⟨x, y, fun q ↦ ⟨f q, by simp [y]⟩, fun q q' j d hy ↦ ?_, fun q q' hy ↦ ?_,
    fun i j q₁ q₂ d hi hdiff ↦ ?_⟩, hnot_sub⟩
  · obtain rfl := of_decide_eq_true hy; simp [x]
  · obtain rfl := of_decide_eq_true hy
    exact ⟨hfP q, fun hR ↦ by_contra fun hnotP ↦ hfnotP q hnotP hR⟩
  · simp only [x, hsingle i j q₁ q₂ hi hdiff]

/-! ### 2. Theorem 3.5 (`\label{thm:shrink-lb}`, `ipec26-full.tex:729-737`) -/

/-- Constant `1`-edge sequence on `eqPred (Fin 2)` refuting verbatim Theorem 3.5
(`ipec26-full.tex:729-737`): with `P = R = eqPred (Fin 2)`, `Q = S = Set.univ`,
`I = ![{0}, {1}]`, `C₁ = 1`, `C₂ = 1`, `ε = 1/2`, every `1`-edge instance `H_i` is conditionally
non-redundant, `(1 * |E_i| ^ (1/2), Set.range I)`-shrinking, and satisfies
`1 ≤ |E_{i+1}| / |E_i| ≤ 1` (since `|E_i| → ∞` is omitted), yet `condNrd R S n = n - 1` fails
`Ω(n^2)`. -/
theorem erratum_thm35_constant_seq_counterexample :
    let P : Set (Fin 2 → Fin 2) := eqPred (Fin 2)
    let Q : Set (Fin 2 → Fin 2) := Set.univ
    let I : Fin 2 → Finset (Fin 2) := ![{0}, {1}]
    let H : ℕ → PartiteHypergraph (Fin 2) (fun _ ↦ Fin 1) :=
      fun _ ↦ { edges := {fun _ ↦ (0 : Fin 1)} }
    let C₁ : ℝ := 1
    let C₂ : ℝ := 1
    let ε : ℝ := 1 / 2
    P.Nonempty ∧ P ⊂ Q ∧ IsSubstructure P Q P Q I ∧
      (∀ i : ℕ, 1 ≤ (H i).edges.card ∧
        IsCondNonRedundant P Q (H i).toUniform ∧
        IsShrinkingBy (H i) (C₁ * ((H i).edges.card : ℝ) ^ ε) (Set.range I) ∧
        1 ≤ ((H (i + 1)).edges.card : ℝ) / ((H i).edges.card : ℝ) ∧
        ((H (i + 1)).edges.card : ℝ) / ((H i).edges.card : ℝ) ≤ C₂) ∧
      ¬ (∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        c * (n : ℝ) ^ ((1 : ℝ) / (1 - ε)) ≤ (condNrd P Q n : ℝ)) := by
  intro P Q I H C₁ C₂ ε
  have hP_ne : P.Nonempty := ⟨![0, 0], rfl⟩
  have hPQ : P ⊂ Q := by
    refine ⟨Set.subset_univ P, fun hsub ↦ ?_⟩
    have h01 : (![0, 1] : Fin 2 → Fin 2) ∈ P := hsub (Set.mem_univ _)
    exact absurd (mem_eqPred_iff.mp h01) (by decide)
  have hsub : IsSubstructure P Q P Q I := by
    refine ⟨fun j u ↦ u ⟨j, by fin_cases j <;> decide⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hid : (fun j : Fin 2 ↦ projTuple (I j) x ⟨j, by fin_cases j <;> decide⟩) = x :=
        funext fun j ↦ rfl
      rwa [hid]
    · have hid : (fun j : Fin 2 ↦ projTuple (I j) x ⟨j, by fin_cases j <;> decide⟩) = x :=
        funext fun j ↦ rfl
      rwa [hid]
  have hseq : ∀ i : ℕ, 1 ≤ (H i).edges.card ∧
      IsCondNonRedundant P Q (H i).toUniform ∧
      IsShrinkingBy (H i) (C₁ * ((H i).edges.card : ℝ) ^ ε) (Set.range I) ∧
      1 ≤ ((H (i + 1)).edges.card : ℝ) / ((H i).edges.card : ℝ) ∧
      ((H (i + 1)).edges.card : ℝ) / ((H i).edges.card : ℝ) ≤ C₂ := by
    intro i
    have hcard : (H i).edges.card = 1 := Finset.card_singleton _
    refine ⟨by omega, ?_, ?_, ?_, ?_⟩
    · rw [isCondNonRedundant_toUniform_iff]
      intro e he
      rw [Finset.mem_singleton.mp he]
      refine ⟨fun j _ ↦ if j = 0 then (0 : Fin 2) else 1, fun e' he' hne ↦ ?_, ?_⟩
      · exact absurd (Finset.mem_singleton.mp he') hne
      · refine ⟨Set.mem_univ _, fun hp ↦ ?_⟩
        exact absurd (mem_eqPred_iff.mp hp) (by decide)
    · rw [isShrinkingBy_def, hcard]
      simp only [Nat.cast_one, Real.one_rpow, mul_one, C₁, div_one, le_refl, true_and]
      rintro _ ⟨j, rfl⟩
      have hproj_le : ((H i).proj (I j)).edges.card ≤ (H i).edges.card :=
        (H i).card_proj_edges_le (I j)
      rw [hcard] at hproj_le
      exact_mod_cast hproj_le
    · simp [H, hcard]
    · simp [H, hcard, C₂]
  have hno_lb : ¬ (∃ c > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      c * (n : ℝ) ^ ((1 : ℝ) / (1 - ε)) ≤ (condNrd P Q n : ℝ)) := by
    rintro ⟨c, hc, N₀, hbound⟩
    let n : ℕ := max (max N₀ 1) (Nat.ceil (2 / c) + 1)
    have hn_ge_N₀ : N₀ ≤ n := (le_max_left _ _).trans (le_max_left _ _)
    have hn_ge_one : 1 ≤ n := (le_max_right _ _).trans (le_max_left _ _)
    have hn_gt : 2 / c < (n : ℝ) := by
      have h1 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 / c) : ℝ) + 1 ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right (max N₀ 1) (Nat.ceil (2 / c) + 1))
      linarith
    have h2_lt_cn : 2 < c * (n : ℝ) := (div_lt_iff₀' hc).mp hn_gt
    have hnrd : condNrd P Q n = n - 1 := by
      change nrd (eqPred (Fin 2)) n = n - 1
      exact nrd_eqPred (Fin 2) (by decide) n hn_ge_one
    have hcast_nrd : (condNrd P Q n : ℝ) ≤ (n : ℝ) := by
      rw [hnrd]; exact_mod_cast Nat.sub_le n 1
    have hexp : (1 : ℝ) / (1 - ε) = 2 := by dsimp [ε]; norm_num
    have hlb := hbound n hn_ge_N₀
    rw [hexp, Real.rpow_two] at hlb
    have hlb' : c * (n : ℝ) * (n : ℝ) ≤ (condNrd P Q n : ℝ) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2n_lt : 2 * (n : ℝ) < c * (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right h2_lt_cn hn_pos
    linarith
  exact ⟨hP_ne, hPQ, hsub, hseq, hno_lb⟩

/-! ### 3. Lemmas 4.4 and 4.5 (`\label{lem:R1S1}`, `\label{lem:R2S2}`, `ipec26-full.tex:821-848`) -/

/-- For every `C₁ > 0` and `ε > 0`, `C₁ * m ^ (-ε) < 1` for all sufficiently large `m : ℕ`, so
the `O(|E|^{-1/4})-shrinking` and `O(|E|^{-1/6})-shrinking` wording in the proofs of Lemmas 4.4
and 4.5 (`ipec26-full.tex:834, 847`) violates the standing requirement `1 ≤ λ` of Definition 3.1
(`IsShrinkingBy`). -/
theorem erratum_rpow_neg_lt_one {C₁ ε : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → C₁ * (m : ℝ) ^ (-ε) < 1 := by
  refine ⟨Nat.ceil (C₁ ^ (1 / ε)) + 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hm_gt : C₁ ^ (1 / ε) < (m : ℝ) := by
    have h1 : C₁ ^ (1 / ε) ≤ (Nat.ceil (C₁ ^ (1 / ε)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (C₁ ^ (1 / ε)) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : C₁ < (m : ℝ) ^ ε := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hC₁.le _) hm_gt hε
    rwa [← Real.rpow_mul hC₁.le, one_div_mul_cancel hε.ne', Real.rpow_one] at h
  rw [Real.rpow_neg hm_pos.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hm_pos ε)]
  exact hpow

private lemma tuple3_mem_r1Pred (a b c : Fin 3) :
    (![a, b, c] : Fin 3 → Fin 3) ∈ r1Pred ↔
      (![a, b] ∈ c6StarPred ∨ (![a, b] ∈ c6Pred ∧ c ≠ 0)) := by
  rw [mem_r1Pred_iff]
  rfl

private lemma tuple3_mem_s1Pred (a b c : Fin 3) :
    (![a, b, c] : Fin 3 → Fin 3) ∈ s1Pred ↔ ![a, b] ∈ c6Pred := by
  rw [mem_s1Pred_iff]
  rfl

/-- On the `p^4`-edge affine-plane instance for `r1Pred | s1Pred` (`p = 2`, `m = 16`), the `{0, 1}`
projection has `8` edges, so `2 * m ^ (1/4) = 4` fails as a lower bound on the shrinking factor
`λ` (confirming `λ = Ω(m^{1/4})`, not `O(m^{1/4})`). -/
theorem erratum_lem44_r1_s1_upper_factor_fails :
    let GEdges := (affinePlaneBipartite_edgeSet_finite 2).toFinset
    let V : Fin 3 → Type := fun j ↦ match j with
      | ⟨0, _⟩ => ZMod 2 × ZMod 2
      | ⟨1, _⟩ => ZMod 2 × ZMod 2
      | ⟨2, _⟩ => Fin 2
    let mkEdge : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) × Fin 2 → (j : Fin 3) → V j :=
      fun p j ↦ match j with
        | ⟨0, _⟩ => p.1.1
        | ⟨1, _⟩ => p.1.2
        | ⟨2, _⟩ => p.2
    let H : PartiteHypergraph (Fin 3) V := by
      classical
      exact { edges := (GEdges ×ˢ (Finset.univ : Finset (Fin 2))).image mkEdge }
    H.edges.card = 16 ∧
      IsCondNonRedundant r1Pred s1Pred H.toUniform ∧
      ¬ (((H.proj ({0, 1} : Finset (Fin 3))).edges.card : ℝ) ≤
        (H.edges.card : ℝ) / (2 * (H.edges.card : ℝ) ^ ((1 : ℝ) / 4))) := by
  classical
  intro GEdges V mkEdge H
  let G := affinePlaneBipartite 2
  have hpair_inj : Function.Injective mkEdge := by
    rintro ⟨⟨u₁, v₁⟩, w₁⟩ ⟨⟨u₂, v₂⟩, w₂⟩ h
    have hu : u₁ = u₂ := congr_fun h 0
    have hv : v₁ = v₂ := congr_fun h 1
    have hw : w₁ = w₂ := congr_fun h 2
    subst hu; subst hv; subst hw; rfl
  have hH_card : H.edges.card = 16 := by
    dsimp only [H, GEdges]
    rw [Finset.card_image_of_injective _ hpair_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin, card_affinePlaneBipartite_edges]
    norm_num
  have hH_nr : IsCondNonRedundant r1Pred s1Pred H.toUniform := by
    have hno4 := (six_le_egirth_iff_no_four_cycle G).mp (six_le_egirth_affinePlaneBipartite 2)
    rw [isCondNonRedundant_toUniform_iff]
    intro e he
    dsimp only [H] at he
    obtain ⟨⟨⟨u₀, v₀⟩, w₀⟩, hp₀, rfl⟩ := Finset.mem_image.mp he
    have huv₀ : G.Adj u₀ v₀ :=
      (Set.Finite.mem_toFinset (affinePlaneBipartite_edgeSet_finite 2)).mp
        (Finset.mem_product.mp hp₀).1
    let ψ₀ : ZMod 2 × ZMod 2 → Fin 3 :=
      fun u ↦ if u = u₀ then 0 else if G.Adj u v₀ then 1 else 2
    let ψ₁ : ZMod 2 × ZMod 2 → Fin 3 :=
      fun v ↦ if v = v₀ then 0 else if G.Adj u₀ v then 1 else 2
    let ψ : (j : Fin 3) → V j → Fin 3
      | ⟨0, _⟩ => ψ₀
      | ⟨1, _⟩ => ψ₁
      | ⟨2, _⟩ => fun w ↦ if w = w₀ then 0 else 1
    refine ⟨ψ, fun e' he' hne ↦ ?_, ?_⟩
    · dsimp only [H] at he'
      obtain ⟨⟨⟨u₁, v₁⟩, w₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he'
      have huv₁ : G.Adj u₁ v₁ :=
        (Set.Finite.mem_toFinset (affinePlaneBipartite_edgeSet_finite 2)).mp
          (Finset.mem_product.mp hp₁).1
      have htuple : (fun j : Fin 3 ↦ ψ j (mkEdge ((u₁, v₁), w₁) j)) =
          ![ψ₀ u₁, ψ₁ v₁, if w₁ = w₀ then 0 else 1] := by
        funext j
        match j with
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl
      rw [htuple, tuple3_mem_r1Pred]
      by_cases huv_eq : (u₁, v₁) = (u₀, v₀)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj huv_eq
        have hw_ne : w₁ ≠ w₀ := fun hw ↦ hne (by subst hw; rfl)
        right
        refine ⟨?_, by simp [hw_ne]⟩
        rw [mem_c6Pred_iff]
        left
        funext i; fin_cases i <;> simp [ψ₀, ψ₁]
      · left
        rw [mem_c6StarPred_iff]
        by_cases hu : u₁ = u₀
        · subst hu
          have hv : v₁ ≠ v₀ := fun hv ↦ huv_eq (Prod.ext rfl hv)
          left
          funext i
          match i with
          | ⟨0, _⟩ => simp [ψ₀]
          | ⟨1, _⟩ => simp [ψ₁, hv, huv₁]
        · by_cases hv : v₁ = v₀
          · subst hv
            right; left
            funext i
            match i with
            | ⟨0, _⟩ => simp [ψ₀, hu, huv₁]
            | ⟨1, _⟩ => simp [ψ₁]
          · by_cases h10 : G.Adj u₁ v₀ <;> by_cases h01 : G.Adj u₀ v₁
            · exfalso
              rcases hno4 u₁ u₀ v₁ v₀ huv₁ h10 h01 huv₀ with rfl | rfl
              · exact hu rfl
              · exact hv rfl
            · right; right; left
              funext i
              match i with
              | ⟨0, _⟩ => simp [ψ₀, hu, h10]
              | ⟨1, _⟩ => simp [ψ₁, hv, h01]
            · right; right; right; left
              funext i
              match i with
              | ⟨0, _⟩ => simp [ψ₀, hu, h10]
              | ⟨1, _⟩ => simp [ψ₁, hv, h01]
            · right; right; right; right
              funext i
              match i with
              | ⟨0, _⟩ => simp [ψ₀, hu, h10]
              | ⟨1, _⟩ => simp [ψ₁, hv, h01]
    · have htuple : (fun j : Fin 3 ↦ ψ j (mkEdge ((u₀, v₀), w₀) j)) = ![0, 0, 0] := by
        funext j
        match j with
        | ⟨0, _⟩ => simp [ψ, ψ₀, mkEdge]
        | ⟨1, _⟩ => simp [ψ, ψ₁, mkEdge]
        | ⟨2, _⟩ => simp [ψ, mkEdge]
      rw [htuple]
      refine ⟨?_, ?_⟩
      · rw [tuple3_mem_s1Pred, mem_c6Pred_iff]
        left; rfl
      · rw [tuple3_mem_r1Pred]
        rintro (hc6 | ⟨_, hne0⟩)
        · rw [mem_c6StarPred_iff] at hc6
          exact absurd hc6 (by decide)
        · exact hne0 rfl
  have hproj_ge : 8 ≤ (H.proj ({0, 1} : Finset (Fin 3))).edges.card := by
    let I : Finset (Fin 3) := {0, 1}
    let f : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) → ((j : I) → V j.1) :=
      fun uv j ↦ mkEdge (uv, (0 : Fin 2)) j.1
    have hf_inj : Function.Injective f := by
      rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
      have hu : u₁ = u₂ := congr_fun h ⟨⟨0, by decide⟩, by decide⟩
      have hv : v₁ = v₂ := congr_fun h ⟨⟨1, by decide⟩, by decide⟩
      exact Prod.ext hu hv
    have hsub : GEdges.image f ⊆ (H.proj I).edges := by
      intro t ht
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp ht
      rw [H.mem_proj_edges I]
      refine ⟨mkEdge ((u, v), (0 : Fin 2)), ?_, rfl⟩
      dsimp only [H]
      exact Finset.mem_image.mpr ⟨((u, v), 0), Finset.mem_product.mpr ⟨huv, Finset.mem_univ 0⟩, rfl⟩
    have hcard_G : GEdges.card = 8 := by
      simpa [GEdges] using card_affinePlaneBipartite_edges 2
    calc
      8 = GEdges.card := hcard_G.symm
      _ = (GEdges.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (H.proj I).edges.card := Finset.card_le_card hsub
  refine ⟨hH_card, hH_nr, fun hle ↦ ?_⟩
  have h16 : ((16 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [hH_card, h16] at hle
  have hproj_real : (8 : ℝ) ≤ ((H.proj ({0, 1} : Finset (Fin 3))).edges.card : ℝ) := by
    exact_mod_cast hproj_ge
  linarith

/-! ### 4. Lemma 4.7 (`\label{lem:J-sym}`, `ipec26-full.tex:924`) -/

/-- The raw `9`-element table entry `(9, 6, 3, 8, 5, ⊥, 8, 4, 1)` in `1`-indexed notation,
i.e., `![8, 5, 2, 7, 4, 0, 7, 3, 0]` in `0`-indexed `Fin 9`. -/
@[expose] def sigma6VerbatimRaw : Fin 9 → Fin 9 := ![8, 5, 2, 7, 4, 0, 7, 3, 0]

/-- The candidate map `J₆ → J₂` (`↥(jSet 5) → ↥(jSet 1)`) induced by `sigma6VerbatimRaw`. -/
@[expose] def sigma6Verbatim (u : ↥(jSet 5)) : ↥(jSet 1) :=
  ⟨sigma6VerbatimRaw u.1,
    mem_jSet_iff.mpr ((by decide : ∀ i : Fin 9, i ≠ 5 → sigma6VerbatimRaw i ≠ 1)
      u.1 (mem_jSet_iff.mp u.2))⟩

/-- `sigma6Verbatim` is not injective (`sigma6VerbatimRaw 3 = sigma6VerbatimRaw 6 = 7`). -/
theorem erratum_sigma6Verbatim_not_injective : ¬ Function.Injective sigma6Verbatim := by
  intro hinj
  have heq : sigma6Verbatim ⟨3, by decide⟩ = sigma6Verbatim ⟨6, by decide⟩ :=
    Subtype.ext rfl
  exact absurd (congrArg Subtype.val (hinj heq)) (by decide)

/-- `sigma6Verbatim` is not surjective onto `↥(jSet 1)` (omitting `6 ∈ jSet 1`). -/
theorem erratum_sigma6Verbatim_not_surjective : ¬ Function.Surjective sigma6Verbatim := by
  intro hsurj
  obtain ⟨⟨i, hi⟩, heq⟩ := hsurj ⟨6, by decide⟩
  have hval : sigma6VerbatimRaw i = 6 := congrArg Subtype.val heq
  fin_cases i <;> simp [sigma6VerbatimRaw] at hval

/-- Composing `projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2))` with `sigma6Verbatim`
produces `(0, 1, 0, 1, 0, 1, 0, 1)`, which has four `1`s and does not belong to
`projPred (jSet 5) boolBCKpPred`. -/
theorem erratum_sigma6Verbatim_not_mem_proj_boolBCKp :
    (projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2)) ∘ sigma6Verbatim) ∉
      projPred (jSet 5) boolBCKpPred := by
  rintro ⟨t, ht, heq⟩
  let u1 : ↥(jSet 5) := ⟨1, by decide⟩
  let u3 : ↥(jSet 5) := ⟨3, by decide⟩
  let u6 : ↥(jSet 5) := ⟨6, by decide⟩
  let u8 : ↥(jSet 5) := ⟨8, by decide⟩
  have h1 : (projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2)) ∘ sigma6Verbatim) u1 = 1 := by
    decide
  have h1' : t 1 = 1 := (congr_fun heq u1).trans h1
  have h3 : (projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2)) ∘ sigma6Verbatim) u3 = 1 := by
    decide
  have h3' : t 3 = 1 := (congr_fun heq u3).trans h3
  have h6 : (projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2)) ∘ sigma6Verbatim) u6 = 1 := by
    decide
  have h6' : t 6 = 1 := (congr_fun heq u6).trans h6
  have h8 : (projTuple (jSet 1) (permMatrixTuple (Equiv.swap 1 2)) ∘ sigma6Verbatim) u8 = 1 := by
    decide
  have h8' : t 8 = 1 := (congr_fun heq u8).trans h8
  rcases mem_boolBCKpPred_iff.mp ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd h3' (by decide)
  · exact absurd h6' (by decide)
  · exact absurd h1' (by decide)
  · exact absurd h1' (by decide)
  · exact absurd h1' (by decide)
  · exact absurd h3' (by decide)

/-! ### 5. Theorem C.1 (`\label{thm:cat5}`, `ipec26-full.tex:1170-1172`) -/

/-- At `n = 2`, `condNrd (projPred {0, 1, 2, 3} cat5Pred) (projPred {0, 1, 2, 3} cat5SupPred) 2`
is strictly less than `(2 : ℝ) ^ (6 / 5)`. -/
theorem erratum_thmC1_unscaled_fails_at_two :
    (condNrd (projPred {0, 1, 2, 3} cat5Pred) (projPred {0, 1, 2, 3} cat5SupPred) 2 : ℝ) <
      (2 : ℝ) ^ ((6 : ℝ) / 5) := by
  rw [← condNrd_p3_q3_eq_projPred 2]
  exact erratum_condNrd_p3_q3_two_lt

/-! ### 6. Lemmas C.4 and C.5 (`\label{lem:P1Q1}`, `\label{lem:P2Q2}`,
  `ipec26-full.tex:1222-1288`) -/

/-- Any subset `I_j ⊆ Fin 3` of cardinality `3` equals `Finset.univ`, so an `I`-substructure on
arity-`3` predicates with `|I_j| = 3` gives no projection shrinkage. -/
theorem erratum_lemC4_C5_size_three_trivial (I : Fin 3 → Finset (Fin 3))
    (hcard : ∀ j, (I j).card = 3) (j : Fin 3) :
    I j = Finset.univ :=
  Finset.eq_univ_of_card (I j) (by simpa using hcard j)

/-- Candidate lookup-table map `(Fin 3 → Fin 3) → (Fin 3 → Fin 3)` with transposed second and
third output coordinates. -/
@[expose] def sigmaLemC5Verbatim (x : Fin 3 → Fin 3) : Fin 3 → Fin 3 :=
  match (x 0).val, (x 1).val, (x 2).val with
  | 0, 0, 0 => ![0, 0, 0]
  | 0, 0, 1 => ![1, 0, 2]
  | 0, 0, 2 => ![1, 0, 2]
  | 0, 1, 0 => ![2, 2, 0]
  | 0, 1, 1 => ![2, 2, 2]
  | 0, 1, 2 => ![2, 2, 2]
  | 1, 0, 0 => ![0, 1, 1]
  | 1, 0, 1 => ![1, 1, 1]
  | 1, 0, 2 => ![1, 1, 1]
  | 1, 2, 0 => ![1, 1, 1]
  | 1, 2, 1 => ![1, 1, 1]
  | 1, 2, 2 => ![1, 1, 1]
  | 2, 1, 0 => ![2, 2, 2]
  | 2, 1, 1 => ![2, 2, 2]
  | 2, 1, 2 => ![2, 2, 2]
  | 2, 2, 0 => ![1, 0, 2]
  | 2, 2, 1 => ![1, 0, 2]
  | 2, 2, 2 => ![1, 0, 2]
  | _, _, _ => ![0, 0, 0]

/-- `sigmaLemC5Verbatim` maps `![0, 0, 1] ∈ r1Pred` to `![1, 0, 2] ∉ q2Pred`. -/
theorem erratum_lemC5_verbatim_not_mem_q2_001 :
    (![0, 0, 1] : Fin 3 → Fin 3) ∈ r1Pred ∧ sigmaLemC5Verbatim ![0, 0, 1] ∉ q2Pred := by
  refine ⟨?_, ?_⟩
  · rw [mem_r1Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide
  · rw [mem_q2Pred_iff, mem_p2Pred_iff]; decide

/-- `sigmaLemC5Verbatim` maps `![0, 1, 0] ∈ r1Pred` to `![2, 2, 0] ∉ q2Pred`. -/
theorem erratum_lemC5_verbatim_not_mem_q2_010 :
    (![0, 1, 0] : Fin 3 → Fin 3) ∈ r1Pred ∧ sigmaLemC5Verbatim ![0, 1, 0] ∉ q2Pred := by
  refine ⟨?_, ?_⟩
  · rw [mem_r1Pred_iff, mem_c6StarPred_iff, mem_c6Pred_iff]; decide
  · rw [mem_q2Pred_iff, mem_p2Pred_iff]; decide

/-- `![0, 0, 0]` and `![0, 0, 1]` belong to `s1Pred` and agree on `{0, 1}`, yet
`sigmaLemC5Verbatim ![0, 0, 0] 0 ≠ sigmaLemC5Verbatim ![0, 0, 1] 0`. -/
theorem erratum_lemC5_verbatim_violates_I1_locality :
    (![0, 0, 0] : Fin 3 → Fin 3) ∈ s1Pred ∧
    (![0, 0, 1] : Fin 3 → Fin 3) ∈ s1Pred ∧
    projTuple ({0, 1} : Finset (Fin 3)) ![0, 0, 0] =
      projTuple ({0, 1} : Finset (Fin 3)) ![0, 0, 1] ∧
    sigmaLemC5Verbatim ![0, 0, 0] 0 ≠ sigmaLemC5Verbatim ![0, 0, 1] 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_s1Pred_iff, mem_c6Pred_iff]; decide
  · rw [mem_s1Pred_iff, mem_c6Pred_iff]; decide
  · funext ⟨i, hi⟩
    fin_cases i <;> first | rfl | exact absurd hi (by decide)
  · decide

end Papers.arxiv_2605_19055
