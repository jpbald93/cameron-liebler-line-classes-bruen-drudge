import BD

/-! Kernel check of the main statements; every axiom list must be
`[propext, Classical.choice, Quot.sound]`. -/

open BD BD.FieldModel

-- (P5) quadratic character sums
#print axioms BD.sum_eta_affine
#print axioms BD.sum_eta_mul_affine
#print axioms BD.sum_eta_sq_sub
#print axioms BD.sum_eta_binary
#print axioms BD.sum_eta_quadratic
#print axioms BD.card_binary_zeros
-- (P3) line types of a quadric
#print axioms BD.card_ptsOn_line
#print axioms BD.line_types
-- O⁻(4,q) machinery
#print axioms BD.refl_isometry
#print axioms BD.exists_isometry_singular
#print axioms BD.exists_isometry_of_eq
#print axioms BD.polar_ne_zero_of_noLine
#print axioms BD.isometry_orbits
#print axioms BD.tangentCount_const
-- Cameron–Liebler classes, Bruen–Drudge
#print axioms BD.isCLClass_compl
#print axioms BD.bd_isCLClass
#print axioms BD.bd_compl_isCLClass
#print axioms BD.bdSet_map_iff
-- (P4) Radon inversion
#print axioms BD.radon_identity
#print axioms BD.radon_inversion
-- (P1), (P2)
#print axioms BD.weights_unique
#print axioms BD.clWeight_invariant
#print axioms BD.weight_formula
#print axioms BD.lines_in_plane
#print axioms BD.penttila
#print axioms BD.residue_congr
-- the field model (§4)
#print axioms BD.FieldModel.phiA_noLine
#print axioms BD.FieldModel.card_quadric
#print axioms BD.FieldModel.sum_eta_phiA
#print axioms BD.FieldModel.bdWeight_total
#print axioms BD.FieldModel.bd_classes_C0
#print axioms BD.FieldModel.C0_orbit_iff
#print axioms BD.FieldModel.C_orbit_iff
#print axioms BD.FieldModel.weight_const_on_rays
#print axioms BD.FieldModel.equation4
#print axioms BD.FieldModel.equation4_symm
-- §5: integers k_P, Lemma 5.1(i); Theorem 1.2 for C₀
#print axioms BD.FieldModel.x_int
#print axioms BD.FieldModel.kdiff
#print axioms BD.FieldModel.lemma51_i
#print axioms BD.FieldModel.card_nonzero_squares
#print axioms BD.FieldModel.card_ray
#print axioms BD.FieldModel.axis_unique
#print axioms BD.FieldModel.axis_exists
#print axioms BD.FieldModel.x_eq_half_mul
#print axioms BD.FieldModel.theorem12_C0
#print axioms BD.FieldModel.no_line_of_x_zero
#print axioms BD.FieldModel.theorem12_C0_half
-- Lemma 5.1(ii), (iii), Lemma 5.2 (first identity)
#print axioms BD.FieldModel.sum_Cray
#print axioms BD.FieldModel.two_sum_Cray
#print axioms BD.FieldModel.four_lines
#print axioms BD.FieldModel.lemma51_ii
#print axioms BD.FieldModel.lemma51_iii
#print axioms BD.FieldModel.lemma52
#print axioms BD.FieldModel.lemma52_second
#print axioms BD.FieldModel.affine_sum_depends
#print axioms BD.FieldModel.card_nonsquares_L
#print axioms BD.FieldModel.affine_line_square_nonsquare
-- Lemma 5.3
#print axioms BD.FieldModel.lemma53
#print axioms BD.FieldModel.lemma53_P1
-- Lemma 5.4 (|O| = 1, together with lemma51_iii)
#print axioms BD.FieldModel.chi_sum_one
#print axioms BD.FieldModel.affine_sum_of_O_empty
#print axioms BD.FieldModel.O_nonempty
#print axioms BD.FieldModel.card_eta_prod
#print axioms BD.FieldModel.O_P0_le_one
#print axioms BD.FieldModel.O_P1_le_one
-- equation (5)
#print axioms BD.FieldModel.exists_form_vanishing
#print axioms BD.FieldModel.affine_sum_notO
#print axioms BD.FieldModel.equation5
#print axioms BD.FieldModel.equation5_P1
-- Theorem 1.4
#print axioms BD.FieldModel.theorem14a
#print axioms BD.FieldModel.theorem14a_points
#print axioms BD.FieldModel.theorem14a_unique
#print axioms BD.FieldModel.lineSum_of_points
#print axioms BD.FieldModel.tangents_of_lineSum
#print axioms BD.FieldModel.mem_image_sigma_iff
#print axioms BD.FieldModel.theorem14
-- Theorems 1.1 / 1.2
#print axioms BD.gcd_sq_add_one_odd
#print axioms BD.gcd_sq_add_one_even
#print axioms BD.eq_half_of_dvd
#print axioms BD.FieldModel.bd_satisfies_theorem11
-- §6: the lines of Lemma 4.2, Lemma 6.1, Lemma 6.2, Lemma 6.3
#print axioms BD.FieldModel.nu_lineVec
#print axioms BD.FieldModel.nu_tauE
#print axioms BD.FieldModel.tauE_map_lineW
#print axioms BD.FieldModel.etaSum_zero_of_tau
#print axioms BD.FieldModel.card_singOn_of_tau
#print axioms BD.FieldModel.line_parity
#print axioms BD.FieldModel.lemma61
#print axioms BD.FieldModel.ortho_alpha
#print axioms BD.FieldModel.fixed_mem_F
#print axioms BD.FieldModel.sum_mulChar_ratio
#print axioms BD.FieldModel.inner_eq
#print axioms BD.FieldModel.inner_ne_re
#print axioms BD.FieldModel.card_eq_pairs
#print axioms BD.FieldModel.lemma62
#print axioms BD.FieldModel.sum_mulChar_eq_zero
#print axioms BD.FieldModel.inversion
#print axioms BD.FieldModel.lemma63
-- (P6) ⇒ the three-character bound used in Lemma 6.2
#print axioms BD.FieldModel.weil3_of_weilBoundSplit
-- Theorem 1.1, "only if" part
#print axioms BD.FieldModel.theorem11_only_if
#print axioms BD.FieldModel.theorem11C0_of_weil
-- non-vacuity (q = 3)
#print axioms BD.NonVacuity.bd_PG33
-- the hypothesis (P6) and the statement it is used for
#check @BD.FieldModel.WeilBoundSplit
#check @BD.FieldModel.Weil3
#check @BD.FieldModel.Theorem11C0
#check @BD.FieldModel.theorem11C0_of_weil
