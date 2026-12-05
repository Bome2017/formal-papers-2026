module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dömötör Pálvölgyi, "Note on
   polychromatic coloring of hereditary hypergraph families II", arXiv:2604.24412v1,
   https://arxiv.org/abs/2604.24412v1. Original paper copyright (c) 2026 Dömötör Pálvölgyi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_24412.FiniteChecker

/-!
# Finite Witness Shard `3` of `8` for `h = 8` (`n = 23`)

This module verifies top-`3`-bit shard `3` (`highMask 20 S = 3145728`) for `PropertyK1`,
`PropertyK2`, and `(appendixFamily 8 3 470000).card` on `Fin 23`.

## Main declarations

- `Papers.arxiv_2604_24412.propertyK1_h8_shard3`
- `Papers.arxiv_2604_24412.propertyK2_h8_shard3`
- `Papers.arxiv_2604_24412.card_h8_shard3`

## Source correspondence

- `h_heavy_polychromatic_paper_final_v11.tex`, Appendix A
  (`\label{app:finite}`, Lemma `\ref{lem:small}`): `h = 8` exhaustive verification, shard `3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_24412

private theorem propertyK1_h8_shard3_l0 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 5 3145728 = true := by decide

private theorem propertyK1_h8_shard3_l1 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 3211264 = true := by decide

private theorem propertyK1_h8_shard3_l2 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 3276800 = true := by decide

private theorem propertyK1_h8_shard3_l3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3342336 = true := by decide

private theorem propertyK1_h8_shard3_l4 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 3407872 = true := by decide

private theorem propertyK1_h8_shard3_l5 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3473408 = true := by decide

private theorem propertyK1_h8_shard3_l6 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3538944 = true := by decide

private theorem propertyK1_h8_shard3_l7 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 3604480 = true := by decide

private theorem propertyK1_h8_shard3_l8 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 4 3670016 = true := by decide

private theorem propertyK1_h8_shard3_l9 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3735552 = true := by decide

private theorem propertyK1_h8_shard3_l10 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3801088 = true := by decide

private theorem propertyK1_h8_shard3_l11 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 3866624 = true := by decide

private theorem propertyK1_h8_shard3_l12 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 3 3932160 = true := by decide

private theorem propertyK1_h8_shard3_l13 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 3997696 = true := by decide

private theorem propertyK1_h8_shard3_l14 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 2 4063232 = true := by decide

private theorem propertyK1_h8_shard3_l15 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 16 1 4128768 = true := by decide

/-- Shard `3` of `PropertyK1` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK1_h8_shard3 :
    recAll (fun a ↦ recK1 (appendixMaskMem 3 470000) a 23 a 1) 20 5 3145728 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step propertyK1_h8_shard3_l0
    propertyK1_h8_shard3_l1) (recAll_step propertyK1_h8_shard3_l2 propertyK1_h8_shard3_l3))
    (recAll_step (recAll_step propertyK1_h8_shard3_l4 propertyK1_h8_shard3_l5) (recAll_step
    propertyK1_h8_shard3_l6 propertyK1_h8_shard3_l7))) (recAll_step (recAll_step (recAll_step
    propertyK1_h8_shard3_l8 propertyK1_h8_shard3_l9) (recAll_step propertyK1_h8_shard3_l10
    propertyK1_h8_shard3_l11)) (recAll_step (recAll_step propertyK1_h8_shard3_l12
    propertyK1_h8_shard3_l13) (recAll_step propertyK1_h8_shard3_l14 propertyK1_h8_shard3_l15))))

private theorem propertyK2_h8_shard3_l0 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 14 3145728 = true := by decide

private theorem propertyK2_h8_shard3_l1 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 3178496 = true := by decide

private theorem propertyK2_h8_shard3_l2 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 3211264 = true := by decide

private theorem propertyK2_h8_shard3_l3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3244032 = true := by decide

private theorem propertyK2_h8_shard3_l4 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 3276800 = true := by decide

private theorem propertyK2_h8_shard3_l5 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3309568 = true := by decide

private theorem propertyK2_h8_shard3_l6 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3342336 = true := by decide

private theorem propertyK2_h8_shard3_l7 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3375104 = true := by decide

private theorem propertyK2_h8_shard3_l8 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 3407872 = true := by decide

private theorem propertyK2_h8_shard3_l9 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3440640 = true := by decide

private theorem propertyK2_h8_shard3_l10 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3473408 = true := by decide

private theorem propertyK2_h8_shard3_l11 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3506176 = true := by decide

private theorem propertyK2_h8_shard3_l12 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3538944 = true := by decide

private theorem propertyK2_h8_shard3_l13 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3571712 = true := by decide

private theorem propertyK2_h8_shard3_l14 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3604480 = true := by decide

private theorem propertyK2_h8_shard3_l15 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 3637248 = true := by decide

private theorem propertyK2_h8_shard3_l16 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 13 3670016 = true := by decide

private theorem propertyK2_h8_shard3_l17 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3702784 = true := by decide

private theorem propertyK2_h8_shard3_l18 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3735552 = true := by decide

private theorem propertyK2_h8_shard3_l19 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3768320 = true := by decide

private theorem propertyK2_h8_shard3_l20 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3801088 = true := by decide

private theorem propertyK2_h8_shard3_l21 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3833856 = true := by decide

private theorem propertyK2_h8_shard3_l22 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3866624 = true := by decide

private theorem propertyK2_h8_shard3_l23 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 3899392 = true := by decide

private theorem propertyK2_h8_shard3_l24 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 12 3932160 = true := by decide

private theorem propertyK2_h8_shard3_l25 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3964928 = true := by decide

private theorem propertyK2_h8_shard3_l26 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 3997696 = true := by decide

private theorem propertyK2_h8_shard3_l27 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 4030464 = true := by decide

private theorem propertyK2_h8_shard3_l28 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 11 4063232 = true := by decide

private theorem propertyK2_h8_shard3_l29 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 4096000 = true := by decide

private theorem propertyK2_h8_shard3_l30 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 10 4128768 = true := by decide

private theorem propertyK2_h8_shard3_l31 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 15 9 4161536 = true := by decide

/-- Shard `3` of `PropertyK2` on `appendixFamily 8 3 470000` (`n = 23`). -/
theorem propertyK2_h8_shard3 :
    recAll (fun x ↦ recK2 (appendixMaskMem 3 470000) x 23 8 x 1 0) 20 14 3145728 = true :=
  (recAll_step (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard3_l0
    propertyK2_h8_shard3_l1) (recAll_step propertyK2_h8_shard3_l2 propertyK2_h8_shard3_l3))
    (recAll_step (recAll_step propertyK2_h8_shard3_l4 propertyK2_h8_shard3_l5) (recAll_step
    propertyK2_h8_shard3_l6 propertyK2_h8_shard3_l7))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard3_l8 propertyK2_h8_shard3_l9) (recAll_step propertyK2_h8_shard3_l10
    propertyK2_h8_shard3_l11)) (recAll_step (recAll_step propertyK2_h8_shard3_l12
    propertyK2_h8_shard3_l13) (recAll_step propertyK2_h8_shard3_l14 propertyK2_h8_shard3_l15))))
    (recAll_step (recAll_step (recAll_step (recAll_step propertyK2_h8_shard3_l16
    propertyK2_h8_shard3_l17) (recAll_step propertyK2_h8_shard3_l18 propertyK2_h8_shard3_l19))
    (recAll_step (recAll_step propertyK2_h8_shard3_l20 propertyK2_h8_shard3_l21) (recAll_step
    propertyK2_h8_shard3_l22 propertyK2_h8_shard3_l23))) (recAll_step (recAll_step (recAll_step
    propertyK2_h8_shard3_l24 propertyK2_h8_shard3_l25) (recAll_step propertyK2_h8_shard3_l26
    propertyK2_h8_shard3_l27)) (recAll_step (recAll_step propertyK2_h8_shard3_l28
    propertyK2_h8_shard3_l29) (recAll_step propertyK2_h8_shard3_l30 propertyK2_h8_shard3_l31)))))

private theorem card_h8_shard3_l0 :
    recCount (appendixMaskMem 3 470000) 16 6 3145728 = 3786 := by decide

private theorem card_h8_shard3_l1 :
    recCount (appendixMaskMem 3 470000) 16 5 3211264 = 2027 := by decide

private theorem card_h8_shard3_l2 :
    recCount (appendixMaskMem 3 470000) 16 5 3276800 = 1994 := by decide

private theorem card_h8_shard3_l3 :
    recCount (appendixMaskMem 3 470000) 16 4 3342336 = 886 := by decide

private theorem card_h8_shard3_l4 :
    recCount (appendixMaskMem 3 470000) 16 5 3407872 = 2075 := by decide

private theorem card_h8_shard3_l5 :
    recCount (appendixMaskMem 3 470000) 16 4 3473408 = 845 := by decide

private theorem card_h8_shard3_l6 :
    recCount (appendixMaskMem 3 470000) 16 4 3538944 = 874 := by decide

private theorem card_h8_shard3_l7 :
    recCount (appendixMaskMem 3 470000) 16 3 3604480 = 278 := by decide

private theorem card_h8_shard3_l8 :
    recCount (appendixMaskMem 3 470000) 16 5 3670016 = 1982 := by decide

private theorem card_h8_shard3_l9 :
    recCount (appendixMaskMem 3 470000) 16 4 3735552 = 883 := by decide

private theorem card_h8_shard3_l10 :
    recCount (appendixMaskMem 3 470000) 16 4 3801088 = 887 := by decide

private theorem card_h8_shard3_l11 :
    recCount (appendixMaskMem 3 470000) 16 3 3866624 = 265 := by decide

private theorem card_h8_shard3_l12 :
    recCount (appendixMaskMem 3 470000) 16 4 3932160 = 858 := by decide

private theorem card_h8_shard3_l13 :
    recCount (appendixMaskMem 3 470000) 16 3 3997696 = 264 := by decide

private theorem card_h8_shard3_l14 :
    recCount (appendixMaskMem 3 470000) 16 3 4063232 = 241 := by decide

private theorem card_h8_shard3_l15 :
    recCount (appendixMaskMem 3 470000) 16 2 4128768 = 49 := by decide

/-- Shard `3` subset count (`18194`) for `appendixFamily 8 3 470000`. -/
theorem card_h8_shard3 :
    recCount (appendixMaskMem 3 470000) 20 6 3145728 = 18194 :=
  (recCount_step (recCount_step (recCount_step (recCount_step card_h8_shard3_l0 card_h8_shard3_l1
    rfl) (recCount_step card_h8_shard3_l2 card_h8_shard3_l3 rfl) rfl) (recCount_step
    (recCount_step card_h8_shard3_l4 card_h8_shard3_l5 rfl) (recCount_step card_h8_shard3_l6
    card_h8_shard3_l7 rfl) rfl) rfl) (recCount_step (recCount_step (recCount_step
    card_h8_shard3_l8 card_h8_shard3_l9 rfl) (recCount_step card_h8_shard3_l10 card_h8_shard3_l11
    rfl) rfl) (recCount_step (recCount_step card_h8_shard3_l12 card_h8_shard3_l13 rfl)
    (recCount_step card_h8_shard3_l14 card_h8_shard3_l15 rfl) rfl) rfl) rfl)

end Papers.arxiv_2604_24412

end
