module

import Main
import GeneralLikelihood
import EndToEnd
import JointGMMNoise
import WeightedL1ApproxByGMM
import Limitations
import UniformApproxByGMM

/--
info: 'cme_uniform_balls_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_inv

/--
info: 'cme_uniform_balls_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_R

/--
info: 'gmm_density_weighted_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gmm_density_weighted_L1

/--
info: 'cme_obs_L1_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_obs_L1_R

/--
info: 'cme_L1_R_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_L1_R_of_injective

/--
info: 'cme_L2_R_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_L2_R_of_injective

/--
info: 'cme_obs_L2_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_obs_L2_R

/--
info: 'cme_mse_R_of_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_R_of_injective

/--
info: 'no_uniform_gmm_approximation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_uniform_gmm_approximation

/--
info: 'no_global_uniform_cme_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_global_uniform_cme_convergence

/--
info: 'gmm_density_uniform' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gmm_density_uniform

/--
info: 'no_uniform_gmm_approximation_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_uniform_gmm_approximation_continuous

/--
info: 'no_L1_L2_of_ker_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms no_L1_L2_of_ker_nonzero

/--
info: 'finite_second_moment_necessary_for_L2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms finite_second_moment_necessary_for_L2

/--
info: 'plain_L1_bounded_moments_not_weighted_L1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms plain_L1_bounded_moments_not_weighted_L1

/--
info: 'weighted_L1_not_bounded_second_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms weighted_L1_not_bounded_second_moment

/--
info: 'clipped_cme_uniform_balls_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_uniform_balls_R

/--
info: 'clipped_cme_L1_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_L1_R

/--
info: 'clipped_cme_L2_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_L2_R

/--
info: 'clipped_cme_mse_R' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_R

/--
info: 'cme_uniform_balls_NL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_NL

/--
info: 'cme_Lpow_NL_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_Lpow_NL_of_bounded

/--
info: 'cme_mse_NL_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_NL_of_bounded

/--
info: 'cme_Lpow_NL_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_Lpow_NL_of_coercive

/--
info: 'cme_mse_NL_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_NL_of_coercive

/--
info: 'clipped_cme_uniform_balls_NL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_uniform_balls_NL

/--
info: 'clipped_cme_Lpow_NL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_Lpow_NL

/--
info: 'clipped_cme_mse_NL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_NL

/--
info: 'cme_uniform_balls_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_Gen

/--
info: 'cme_Lpow_Gen_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_Lpow_Gen_of_dom

/--
info: 'cme_mse_Gen_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_Gen_of_dom

/--
info: 'clipped_cme_uniform_balls_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_uniform_balls_Gen

/--
info: 'clipped_cme_Lpow_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_Lpow_Gen

/--
info: 'clipped_cme_mse_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_Gen

/--
info: 'isProbLikelihood_additiveNoise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isProbLikelihood_additiveNoise

/--
info: 'isProbLikelihood_heteroscedasticGaussian' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms isProbLikelihood_heteroscedasticGaussian

/--
info: 'cme_mse_gmm_NL_of_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_gmm_NL_of_bounded

/--
info: 'cme_mse_gmm_NL_of_coercive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_gmm_NL_of_coercive

/--
info: 'clipped_cme_mse_gmm_NL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_gmm_NL

/--
info: 'cme_uniform_balls_gmm_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_gmm_Gen

/--
info: 'cme_mse_gmm_Gen_of_dom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_mse_gmm_Gen_of_dom

/--
info: 'clipped_cme_mse_gmm_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_gmm_Gen

/--
info: 'cme_uniform_balls_joint_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cme_uniform_balls_joint_Gen

/--
info: 'clipped_cme_mse_joint_Gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms clipped_cme_mse_joint_Gen

/--
info: 'gmm_joint_linear_cme_uniform_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gmm_joint_linear_cme_uniform_balls

/--
info: 'gmm_joint_linear_clipped_cme_universality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms gmm_joint_linear_clipped_cme_universality
