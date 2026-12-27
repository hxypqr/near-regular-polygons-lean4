import Polygon

/-! Inspect the statements first. Printing axioms alone does not expose parameters. -/
#print Polygon.Body
#print Polygon.Matches
#print Polygon.Stability
#check Polygon.near_triangle_convex
#check Polygon.near_square_convex
#check Polygon.convex_three_four
#check Polygon.general_wave_inverse
#print Polygon.Hexagon.Packet.Localizations
#print Polygon.Transfer.BandFormula
#check Polygon.Transfer.Shear.Prefix.continue_moment
#print Polygon.Transfer.NormalForm.Propagation
#print Polygon.Hexagon.Packet.Partition
#check Polygon.Transfer.Shear.Order.LocalTrace.band
#check Polygon.Transfer.Shear.Order.double_residue
#print Polygon.Hexagon.Packet.PhysicalCharts
#check Polygon.Transfer.Shear.Order.StringOf.propagation
#check Polygon.Transfer.Shear.Order.Double.shifts
#print Polygon.Transfer.NormalForm.LocalPropagation
#print Polygon.Transfer.Shear.Catalog
#check Polygon.Transfer.Shear.Order.StringOf.terminal
#check Polygon.local_wave_inverse
#check Polygon.local_wave_high
#check Polygon.twist_wave_high
#print Polygon.Transfer.Shear.TwistCatalog
#check Polygon.Transfer.Shear.Order.StringOf.inner_result
#check Polygon.Transfer.Shear.Label.side_row
#check Polygon.Transfer.Shear.Order.StringOf.twist_alignment
#check Polygon.Transfer.Shear.Core.Layout.side_formula
#check Polygon.Transfer.Shear.Core.Layout.integer_twists
#check Polygon.Transfer.Shear.IntegerStrings.catalogs
#check Polygon.cylinder_wave_high
#print Polygon.Transfer.Shear.Core.FanTests
#print Polygon.Transfer.Shear.Core.TraceTests
#check Polygon.Transfer.Shear.Core.FanTests.catalogs
#check Polygon.fan_wave_high
#check Polygon.fan_wave_inverse
#print Polygon.Transfer.NormalForm.Sectors.RegionModels
#print Polygon.Transfer.Shear.Core.Layout.LocalWaves
#check Polygon.Transfer.Shear.Core.Layout.word_bound
#check Polygon.Transfer.Shear.Core.Layout.recover
#check Polygon.Transfer.Shear.Axis.canonical_trajectory
#check Polygon.Hexagon.Packet.Spectral.Region.sector_window
#check Polygon.Transfer.Shear.Core.Layout.physical_recovery
#print Polygon.Transfer.Shear.CutTable
#check Polygon.CornerRate.Sector.besselSeries_eq
#check Polygon.routed_wave_inverse
#print Polygon.Transfer.Shear.Core.Routed
#print Polygon.Transfer.Shear.Core.Layout.RoutesTest
#check Polygon.Transfer.NormalForm.Sectors.Setup.wave_formula
#check Polygon.Transfer.Shear.Label.actual
#check Polygon.Transfer.Shear.Label.Starts.iff_word
#check Polygon.CornerRate.Angle.Sommerfeld.diffraction_front
#check Polygon.trajectory_wave_inverse
#print Polygon.Transfer.Shear.Core.ShotData
#print Polygon.Transfer.Shear.Label.Marked
#check Polygon.CornerRate.Sector.retarded_pair_heat
#check Polygon.Transfer.Shear.Axis.physical_leg
#check Polygon.Transfer.Shear.Axis.Strips.Wrap.double_fold
#check Polygon.Hexagon.Packet.Spectral.Region.retarded_window
#check Polygon.Transfer.Shear.cutTable
#check Polygon.Transfer.Shear.Label.unique_launch
#check Polygon.Transfer.Shear.Label.physical_launch
#check Polygon.pulse_wave_inverse
#print Polygon.Transfer.Shear.Core.PulseData
#check Polygon.Transfer.Shear.Core.Arms.side_launch
#check Polygon.Transfer.Shear.Core.Arms.chord_launch
#check Polygon.Transfer.Shear.Core.Arms.side_fits
#check Polygon.Transfer.Shear.Core.Arms.chord_fits
#check Polygon.arm_wave_inverse
#check Polygon.arm_wave_high
#check Polygon.Transfer.Shear.Core.Arms.physicalWords_spec
#check Polygon.spatial_wave_inverse
#check Polygon.Transfer.NormalForm.Sectors.Subdivision.localize
#check Polygon.Transfer.NormalForm.Sectors.Mesh.reduced_split
#check Polygon.Transfer.NormalForm.Sectors.Subdivision.clear_localize
#check Polygon.Transfer.NormalForm.Sectors.Subdivision.flight_test
#check Polygon.Transfer.NormalForm.Sectors.Mesh.localized_isolated
#check Polygon.Transfer.NormalForm.Sectors.exterior_reduction
#check Polygon.Transfer.NormalForm.Sectors.Mesh.observed_exterior
#check Polygon.Transfer.NormalForm.Sectors.Mesh.localized_resolved
#check Polygon.Transfer.NormalForm.Sectors.planar_window
#check Polygon.Transfer.NormalForm.Sectors.two_times
#check Polygon.Transfer.NormalForm.Cone.Slab.semi_symbol
#check Polygon.Transfer.Shear.IsolatedWindow.wave_record
#check Polygon.Transfer.NormalForm.Sectors.represented_trace
#check Polygon.Transfer.NormalForm.Sectors.Reference.alternatives
#check Polygon.Transfer.NormalForm.Sectors.Reflection.translate
#check Polygon.Transfer.NormalForm.Sectors.Reference.direct_walls
#check Polygon.Transfer.NormalForm.Sectors.resolved_trace
#check Polygon.Transfer.NormalForm.Sectors.corner_trace
#check Polygon.Transfer.NormalForm.Sectors.Mesh.DirectSlot.rapid
#check Polygon.Transfer.NormalForm.Sectors.assigned_trace
#check Polygon.Transfer.NormalForm.Sectors.strict_trace
#check Polygon.stationary_wave_inverse
#check Polygon.Transfer.NormalForm.Sectors.selected_trace
#check Polygon.Transfer.NormalForm.Sectors.StationaryEstimates.approximation
#check Polygon.Transfer.NormalForm.Sectors.Mesh.AngularSeparation.truncate
#check Polygon.Transfer.NormalForm.Sectors.Mesh.schur_word_many
#check Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.resolve_packets
#check Polygon.Transfer.NormalForm.Sectors.Mesh.RapidTest.smooth
#check Polygon.Transfer.NormalForm.Sectors.tip_replacement
#check Polygon.Transfer.NormalForm.Sectors.Coherent.radial_rapid
#check Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.initial_bound
#check Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.leading_jets
#check Polygon.Transfer.NormalForm.Sectors.Mesh.initial_pairs
#check Polygon.Transfer.NormalForm.Sectors.Mesh.excess_of_propagation
#check Polygon.Transfer.Shear.Billiard.Angular.terminal_test
#check Polygon.Hexagon.Packet.Spectral.Evolution.Forced.duhamel
#check Polygon.Transfer.NormalForm.Sectors.Mesh.pass_duhamel
#check Polygon.square_inverse
#check Polygon.square_finite
#check Polygon.isospectral_area_perimeter
#check Polygon.regular_hull_rigidity
#check Polygon.physical_inverse
#print Polygon.PhysicalRank
#print Polygon.CornerRate.Angle.AngularExpansion
#print Polygon.Capacity.BesselInputs
#print Polygon.Hexagon.Physical.Bounds
#print Polygon.Hexagon.Physical.Arithmetic
#check Polygon.concrete_inverse
#check Polygon.polygon_inverse_of_paths
#print Polygon.PathData
#print Polygon.Hexagon.Graded.Specializes
#print Polygon.CornerRate.Sector.Propagation
#print Polygon.Capacity.BoundaryInputs
#check Polygon.Hinge.Tent.FourBridge.joint
#check Polygon.CornerRate.Kernel.pointwise_diagonal
#print Polygon.SideKernel.BridgeComparison
#print Polygon.SideKernel.BoundaryValues
#check Polygon.regular_inverse
#check Polygon.triangle_finite
#check Polygon.triangle_inverse
#check Polygon.hexagon_stability
#print Polygon.SideKernel.Traces
#print Polygon.SideKernel.Ground
#print Polygon.WaveData
#check Polygon.trace_inverse
#print Polygon.Hinge.Tent.FourBridge.FiniteBridge
#print Polygon.WaveEstimates
#check Polygon.finite_bridge_inverse
#check Polygon.Hinge.Tent.FourBridge.positive_law
#check Polygon.Hinge.Tent.FourBridge.polygon_comparison
#check Polygon.Hinge.Tent.FourBridge.wedge_formula
#print Polygon.WaveBounds
#print Polygon.Capacity.HelmInputs
#check Polygon.boundary_inverse
#print Polygon.WaveRemainders
#check Polygon.regularity_inverse
#print Polygon.MovingEstimates
#check Polygon.moving_inverse
#check Polygon.moving_small
#check Polygon.planar_inverse
#print Polygon.Wedge.Formula
#check Polygon.Tail.marked_arcs
#check Polygon.Tail.arc_heat
#check Polygon.physicalHeat
#check Polygon.physical_covers
#check Polygon.Square.start_spec
#check Polygon.Square.square_resolution
#check Polygon.OrbitFactor.selected_square_dimension
#check Polygon.triangle_generation
#check Polygon.OrbitFactor.Low.triangle_inputs
#check Polygon.Tail.marked_series
#check Polygon.Tail.marked_estimates
#check Polygon.Tail.physical_pieces
#print Polygon.Tail.Physical.Pieces
#print Polygon.Tail.Physical.chain
#print Polygon.Tail.Physical.Partitions
#print Polygon.Tail.AffineForms
#print Polygon.Tail.AnalyticForms
#print Polygon.Tail.WeakModes
#print Polygon.Tail.Disks
#print Polygon.RankInput
#print Polygon.Hexagon.Concrete.EntryData
#check Polygon.square_generation
#check Polygon.OrbitFactor.Quad.Weighted.limits
#check Polygon.OrbitFactor.Quad.Weighted.square_rows
#print Polygon.OrbitFactor.Quad.Weighted.Limits
#print Polygon.OrbitFactor.Quad.Weighted.Test
#check Polygon.OrbitFactor.Quad.Weighted.Limits.rows
#check Polygon.Square.System.complement_bound
#print Polygon.OrbitFactor.Quad.Physical.Frames
#print Polygon.OrbitFactor.Quad.Physical.EvenFrame
#print Polygon.OrbitFactor.Quad.Physical.OddFrame
#check Polygon.Square.Domain.diagonal_formula
#check Polygon.Square.Domain.coupling_formula
#check Polygon.OrbitFactor.Quad.Physical.Frames.rows
#print Polygon.OrbitFactor.Low.SquareRows
#print Polygon.Transfer.WordFormula
#print Polygon.Capacity.SeriesInputs
#check Polygon.CornerRate.Kernel.heat_diagonal
#print Polygon.CornerRate.Construction.HeatDiagonal
#print Polygon.CornerRate.Cameron.Diagonal
#check Polygon.CornerRate.Kernel.row_energy
#check Polygon.CornerRate.Kernel.test_derivative
#print Polygon.CornerRate.Kernel.Evolution
#print Polygon.CornerRate.Kernel.WeakRows
#print Polygon.CornerRate.Kernel.Represents
#print Polygon.CornerRate.Kernel.HeatEquation
#print Polygon.CornerRate.Kernel.Rows
#print Polygon.CornerRate.Kernel.killed
#print Polygon.CornerRate.Kernel.Identification
#print Polygon.CornerRate.Kernel.LocalKernel
#print Polygon.CornerRate.Kernel.Flow
#print Polygon.CornerRate.Cameron.Raw
#print Polygon.CornerRate.Motion.Brownian
#check Polygon.series_inverse
#print Polygon.OrbitFactor.MarkedSeries
#print Polygon.SideKernel.Values
#print Polygon.Hinge.Tent.Excursion
#print Polygon.Hinge.Tent.Joint
#check Polygon.first_gap
#check Polygon.marked_finite
#check Polygon.marked_stability
#print Polygon.MarkedHeat
#check Polygon.canonical_finite
#check Polygon.canonical_stability
#print Polygon.HeatChart
#check Polygon.inverse_problem
#check Polygon.finite_inverse_problem
#check Polygon.finite_spectrum
#print Polygon.Atlas
#print Polygon.Erosion.Geometry
#print Polygon.Generation
#print Polygon.Clusters.BoundaryLimits

#print axioms Polygon.exists_regular
#print axioms Polygon.vertex_injective
#print axioms Polygon.Trials.exists_admissible
#print axioms Polygon.eigen_ordered
#print axioms Polygon.full_clusters
#print axioms Polygon.scaled_inclusion
#print axioms Polygon.strip
#print axioms Polygon.Strict.rellich
#print axioms Polygon.strict_unconditional
#print axioms Polygon.Trials.disk_bound
#print axioms Polygon.Selection.inradius
#print axioms Polygon.Selection.spectral_continuity
#print axioms Polygon.Selection.finite_compactness
#print axioms Polygon.Erosion.Law.formula
#print axioms Polygon.Erosion.Bounds.average_upper
#print axioms Polygon.Erosion.Geometry.coefficients
#print axioms Polygon.Angles.support_of_equal_gaps
#print axioms Polygon.Tangential.rigidity
#print axioms Polygon.regular_unique
#print axioms Polygon.Grid.homogeneous
#print axioms Polygon.HeatSpan.Expansion.coefficients
#print axioms Polygon.ShapeRate.Arc.rate
#print axioms Polygon.JetSpan.triangle_span
#print axioms Polygon.Square.square_jet_span
#print axioms Polygon.Hexagon.rank_lift
#print axioms Polygon.Radicals.independent
#print axioms Polygon.Twist.collision
#print axioms Polygon.Compression.exists_contract
#print axioms Polygon.Compression.bounded_blocks
#print axioms Polygon.Compression.admissible
#print axioms Polygon.Mirror.interpolate
#print axioms Polygon.Wave.moment_vanishing
#print axioms Polygon.Wave.FinalResidue.isolate
#print axioms Polygon.Wave.rank_from_traces
#print axioms Polygon.Hinge.bridge_of_exits
#print axioms Polygon.Four.impossible
#print axioms Polygon.Capacity.normalized_shifts
#print axioms Polygon.Clusters.shift_data_of_hinge_cuts
#print axioms Polygon.Chart.finite_local
#print axioms Polygon.Generation.span
#print axioms Polygon.finite_spectrum
#print axioms Polygon.finite_identification
#print axioms Polygon.finite_inverse_problem
#print axioms Polygon.inverse_problem
#print axioms Polygon.Capacity.boundary_limits
#print axioms Polygon.Capacity.boundary_limits_rotated
#print axioms Polygon.Folding.side
#print axioms Polygon.finite_from_capacity
#print axioms Polygon.Compression.admissible_chords
#print axioms Polygon.CornerRate.Model.arc
#print axioms Polygon.ShapeRate.from_models
#print axioms Polygon.Capacity.vertex_gap
#print axioms Polygon.gap_attained
#print axioms Polygon.gap_zero_iff
#print axioms Polygon.Contact.construct
#print axioms Polygon.Contact.Frame.hull
#print axioms Polygon.Contact.reference_frame
#print axioms Polygon.Contact.outer_polygons
#print axioms Polygon.Contact.convergence
#print axioms Polygon.Contact.arclength
#print axioms Polygon.Strict.weighted_windows
#print axioms Polygon.Strict.trial_basis
#print axioms Polygon.Strict.bessel
#print axioms Polygon.trial_count
#print axioms Polygon.eigen_linear
#print axioms Polygon.first_positive
#print axioms Polygon.heat_summable
#print axioms Polygon.cutoff_iff
#print axioms Polygon.OrbitMark.mark_limit
#print axioms Polygon.OrbitMark.realize
#print axioms Polygon.OrbitMark.ortho_vertex
#print axioms Polygon.OrbitMetric.minimum
#print axioms Polygon.OrbitMetric.finite_generators
#print axioms Polygon.OrbitMetric.generates_low
#print axioms Polygon.finite_from_packets
#print axioms Polygon.stability_from_packets
#print axioms Polygon.CornerRate.regular_mixed
#print axioms Polygon.CornerRate.regular_disk_exact
#print axioms Polygon.CornerRate.outer_integrable
#print axioms Polygon.CornerRate.regular_bridge_trace
#print axioms Polygon.CornerRate.Sides.regular_arc
#print axioms Polygon.uniform_sector_cost
#print axioms Polygon.stability_from_sectors
#print axioms Polygon.Capacity.Spaces.op_zero
#print axioms Polygon.Capacity.DiskInputs.boundary_limits
#print axioms Polygon.Capacity.FourierData.sectors
#print axioms Polygon.Capacity.PDEInputs.rotated
#print axioms Polygon.Capacity.PDEInputs.sectorData
#print axioms Polygon.canonical_finite
#print axioms Polygon.canonical_stability
#print axioms Polygon.Strict.local_log_bound
#print axioms Polygon.Strict.changing_sequence
#print axioms Polygon.Strict.crossing_estimate
#print axioms Polygon.Strict.no_sign_change
#print axioms Polygon.first_gap
#print axioms Polygon.OrbitMark.dimension
#print axioms Polygon.OrbitMark.cyclic_fixed_all
#print axioms Polygon.OrbitMark.marking_center
#print axioms Polygon.OrbitMark.gap_bound
#print axioms Polygon.OrbitFactor.factor
#print axioms Polygon.Capacity.ConvexCut.hinge
#print axioms Polygon.Capacity.SideCut.hinge
#print axioms Polygon.Capacity.PDEInputs.of_sides
#print axioms Polygon.CornerRate.regular_area
#print axioms Polygon.CornerRate.regular_ratio
#print axioms Polygon.CornerRate.regular_quadratic
#print axioms Polygon.CornerRate.regular_outer_expected
#print axioms Polygon.CornerRate.regular_reference
#print axioms Polygon.CornerRate.regular_trace_explicit
#print axioms Polygon.HeatArcs.realization
#print axioms Polygon.MarkedHeat.center
#print axioms Polygon.marked_finite
#print axioms Polygon.marked_stability
#print axioms Polygon.Hinge.Tent.atomless
#print axioms Polygon.Hinge.Tent.peak_exit
#print axioms Polygon.Hinge.Tent.rare
#print axioms Polygon.Hinge.Tent.Excursion.exits_limit
#print axioms Polygon.Hinge.Tent.Excursion.bridge
#print axioms Polygon.Hinge.Tent.survival_open
#print axioms Polygon.Hinge.Tent.Joint.bridge
#print axioms Polygon.Chord.side
#print axioms Polygon.Chord.separated
#print axioms Polygon.Chord.contained
#print axioms Polygon.Chord.slope_bound
#print axioms Polygon.SideKernel.quotient
#print axioms Polygon.SideKernel.normal_limit
#print axioms Polygon.SideKernel.survive
#print axioms Polygon.SideKernel.Values.bridge
#print axioms Polygon.CornerRate.calibrated_geometry
#print axioms Polygon.CornerRate.geometry_of_curvature
#print axioms Polygon.Capacity.GraphCut.hinge
#print axioms Polygon.Capacity.StripInputs.hinge
#print axioms Polygon.OrbitFactor.MarkedSeries.chart
#print axioms Polygon.Dihedral.generated
#print axioms Polygon.Dihedral.finite_generation
#print axioms Polygon.Dihedral.slice_generators
#print axioms Polygon.Dihedral.heat_chart
#print axioms Polygon.slice_covers
#print axioms Polygon.series_inverse
#print axioms Polygon.SideKernel.Values.scale_bound
#print axioms Polygon.SideKernel.Values.one_wall
#print axioms Polygon.Capacity.ChartInputs.hinge
#print axioms Polygon.Dihedral.selected_card
#print axioms Polygon.Dihedral.noether
#print axioms Polygon.Capacity.FrameInputs.hinge
#print axioms Polygon.Capacity.DensityInputs.hinge
#print axioms Polygon.CornerRate.oriented_geometry
#print axioms Polygon.OrbitMark.mirrorEdges_physical
#print axioms Polygon.OrbitMark.chord_first
#print axioms Polygon.OrbitMark.mirror_transverse
#print axioms Polygon.OrbitFactor.Invariants.presentationMap_precomp
#print axioms Polygon.SideKernel.Values.corner
#print axioms Polygon.SideKernel.first_term
#print axioms Polygon.SideKernel.Values.profile_bound
#print axioms Polygon.SideKernel.Values.closed_sum
#print axioms Polygon.SideKernel.Values.power
#print axioms Polygon.SideKernel.density_of_trace
#print axioms Polygon.Wedge.estimate
#print axioms Polygon.Wedge.diagonal_bound
#print axioms Polygon.Wedge.Formula.small
#print axioms Polygon.planar_inverse
#print axioms Polygon.gapHeight_dist
#print axioms Polygon.gapCutoff_cofinal
#print axioms Polygon.gapHeight_cofinal
#print axioms Polygon.gap_zero
#print axioms Polygon.RankInput.generation
#print axioms Polygon.OrbitFactor.MarkedSeries.generation_from_words
#print axioms Polygon.OrbitFactor.MarkedSeries.generation_from_three
#print axioms Polygon.Tail.Estimates.jets
#print axioms Polygon.Tail.Circle.limit
#print axioms Polygon.Tail.count
#print axioms Polygon.Tail.above_eq
#print axioms Polygon.Tail.Extends.line
#print axioms Polygon.Tail.Extends.real_analytic
#print axioms Polygon.Tail.Disks.estimates
#print axioms Polygon.Tail.Disks.heat
#print axioms Polygon.Tail.tail_germ
#print axioms Polygon.CornerRate.PlanarLaw.fans
#print axioms Polygon.CornerRate.intrinsic_geometry
#print axioms Polygon.Capacity.GradientPatches.area
#print axioms Polygon.Capacity.GradientInputs.hinge
#print axioms Polygon.Capacity.SobolevInputs.hinge
#print axioms Polygon.CornerRate.finite_bundle_geometry
#print axioms Polygon.CornerRate.finite_test_extension
#print axioms Polygon.CornerRate.MeasureLaw.inequality
#print axioms Polygon.CornerRate.MeasureLaw.equality
#print axioms Polygon.CornerRate.MeasureLaw.inradius
#print axioms Polygon.OrbitFactor.MarkedSeries.generation_from_strings
#print axioms Polygon.Tail.moment_dt
#print axioms Polygon.Tail.jump_const
#print axioms Polygon.Tail.diff_limit
#print axioms Polygon.Tail.diff_integral
#print axioms Polygon.Tail.jump_negative
#print axioms Polygon.Tail.jump_positive
#print axioms Polygon.Tail.jump_two
#print axioms Polygon.Tail.jump_formula
#print axioms Polygon.Tail.summable_columns
#print axioms Polygon.Tail.spectral_atom
#print axioms Polygon.Tail.spectral_identity
#print axioms Polygon.Tail.Resolvents.contours
#print axioms Polygon.Tail.Contours.disks
#print axioms Polygon.Tail.Resolvents.estimates
#print axioms Polygon.Tail.small_inverse
#print axioms Polygon.Tail.ball_inverse
#print axioms Polygon.Tail.diagonal_bound
#print axioms Polygon.Tail.Pencils.resolvents
#print axioms Polygon.Tail.Pencils.estimates
#print axioms Polygon.Transfer.motion
#print axioms Polygon.Transfer.observed_heat
#print axioms Polygon.Transfer.clusters
#print axioms Polygon.Transfer.annihilate
#print axioms Polygon.Tail.fourth
#print axioms Polygon.Tail.mass_bound
#print axioms Polygon.Capacity.ConcreteInputs.hinge
#print axioms Polygon.Transfer.OscillatoryTests.strings
#print axioms Polygon.Transfer.OscillatoryTests.generation
#print axioms Polygon.Transfer.Experiment.derive
#print axioms Polygon.CornerRate.disk_perimeter
#print axioms Polygon.CornerRate.planar_equality
#print axioms Polygon.CornerRate.planar_inequality
#print axioms Polygon.CornerRate.steiner_geometry
#print axioms Polygon.CornerRate.steiner_formula
#print axioms Polygon.CornerRate.measure_perimeter
#print axioms Polygon.CornerRate.finite_max_integral
#print axioms Polygon.CornerRate.isoperimetric
#print axioms Polygon.CornerRate.isoperimetric_rigid
#print axioms Polygon.Capacity.Dirichlet.eigenpairs
#print axioms Polygon.Capacity.Dirichlet.eigen_eq
#print axioms Polygon.Capacity.Dirichlet.basis
#print axioms Polygon.Capacity.RealInputs.hinge
#print axioms Polygon.Transfer.TraceFormula.generation
#print axioms Polygon.Transfer.smooth_test
#print axioms Polygon.Transfer.Cutoff.smooth_trace
#print axioms Polygon.Tail.massCLM_apply
#print axioms Polygon.Tail.tracePair_bound
#print axioms Polygon.Tail.tracePair_sum
#print axioms Polygon.Tail.pairedTrace_bound
#print axioms Polygon.Tail.trace_of_similarity
#print axioms Polygon.Tail.Spectrum.trace
#print axioms Polygon.Tail.Forms.pencils
#print axioms Polygon.Tail.diagonal_norm
#print axioms Polygon.Tail.base_bound
#print axioms Polygon.Tail.recover_mode
#print axioms Polygon.Tail.Representation.normalized
#print axioms Polygon.Tail.Pullback.estimates
#print axioms Polygon.Tail.scale_exists
#print axioms Polygon.Tail.normalizer_cont
#print axioms Polygon.Tail.diag_unit
#print axioms Polygon.Tail.field_unit
#print axioms Polygon.Tail.diagonal_exists
#print axioms Polygon.Tail.normalized_mass_bound
#print axioms Polygon.Tail.unperturbed_mode
#print axioms Polygon.Tail.left_bound
#print axioms Polygon.Tail.gram_matrix
#print axioms Polygon.Tail.scaled_perturb
#print axioms Polygon.Tail.Lines.norm_bound
#print axioms Polygon.Tail.profile_unit
#print axioms Polygon.Tail.actual_lines
#print axioms Polygon.Tail.AnalyticForms.estimates
#print axioms Polygon.Tail.AnalyticForms.contours
#print axioms Polygon.Capacity.Dirichlet.supported
#print axioms Polygon.Capacity.Dirichlet.contact_setting
#print axioms Polygon.Capacity.RatioInputs.hinge
#print axioms Polygon.CornerRate.Motion.Brownian.wiener
#print axioms Polygon.CornerRate.Motion.Brownian.tail
#print axioms Polygon.CornerRate.wiener_geometry
#print axioms Polygon.Transfer.WordFormula.generation
#print axioms Polygon.Tail.Fan.analytic_forms
#print axioms Polygon.Tail.Fan.forms_zero
#print axioms Polygon.Tail.AffineForms.estimates
#print axioms Polygon.Tail.AffineForms.contours
#print axioms Polygon.Capacity.SmoothInputs.hinge
#print axioms Polygon.Capacity.LiftInputs.hinge
#print axioms Polygon.CornerRate.Cameron.Raw.schilder
#print axioms Polygon.CornerRate.Cameron.Raw.geometry
#print axioms Polygon.OrbitFactor.Low.TriangleInput.generation
#print axioms Polygon.OrbitFactor.Low.SquareInput.generation
#print axioms Polygon.OrbitFactor.Low.SquareRows.generation
#print axioms Polygon.Hexagon.HexRows.generation
#print axioms Polygon.Tail.Physical.weak
#print axioms Polygon.Tail.Physical.on_mass
#print axioms Polygon.Tail.Physical.singular
#print axioms Polygon.Tail.CX.ortho
#print axioms Polygon.Tail.CX.basis_apply
#print axioms Polygon.Tail.CX.norm_mul
#print axioms Polygon.Tail.CX.equiv_real
#print axioms Polygon.Tail.Physical.pulled_mode
#print axioms Polygon.Tail.Physical.ChangeOfVariables.affine
#print axioms Polygon.Tail.Physical.assembled
#print axioms Polygon.Tail.Physical.FanChange.estimates
#print axioms Polygon.Tail.Physical.one_piece
#print axioms Polygon.Tail.Physical.test
#print axioms Polygon.Tail.Physical.RealChange.fan
#print axioms Polygon.Tail.Physical.extend_dense
#print axioms Polygon.Tail.Physical.bound
#print axioms Polygon.Tail.Physical.core_change
#print axioms Polygon.Tail.Physical.trials_dense
#print axioms Polygon.Tail.Physical.SmoothTransport.change
#print axioms Polygon.Tail.Physical.SmoothTransport.estimates
#print axioms Polygon.Capacity.ExteriorInputs.hinge
#print axioms Polygon.Capacity.ClassicalInputs.hinge
#print axioms Polygon.Capacity.InteriorInputs.hinge
#print axioms Polygon.CornerRate.Construction.ProjectiveMotion.pre_exists
#print axioms Polygon.CornerRate.Construction.ApproxMotion.modification
#print axioms Polygon.CornerRate.Construction.scalar_exists
#print axioms Polygon.CornerRate.Construction.ApproxMotion.real_brownian_exists
#print axioms Polygon.CornerRate.Construction.standard_raw
#print axioms Polygon.CornerRate.Construction.standard_unique
#print axioms Polygon.CornerRate.Construction.standardProjection
#print axioms Polygon.CornerRate.Construction.standardGeometry
#print axioms Polygon.Hexagon.Concrete.inj
#print axioms Polygon.Hexagon.Concrete.i_values
#print axioms Polygon.Hexagon.Concrete.radical_values
#print axioms Polygon.Hexagon.Concrete.root_unit
#print axioms Polygon.Hexagon.Concrete.certificate
#print axioms Polygon.Tail.Fan.radial_pos
#print axioms Polygon.Tail.Fan.left_ray
#print axioms Polygon.Tail.Fan.right_ray
#print axioms Polygon.Tail.Fan.determinant
#print axioms Polygon.Tail.Fan.image
#print axioms Polygon.Tail.Fan.positive
#print axioms Polygon.Tail.Fan.substitution
#print axioms Polygon.Tail.Physical.algebra
#print axioms Polygon.Tail.Physical.on_moved
#print axioms Polygon.Tail.Physical.local_forms
#print axioms Polygon.Tail.Physical.assemble_matches
#print axioms Polygon.Tail.Physical.Pieces.estimates
#print axioms Polygon.Hexagon.Concrete.unity_values
#print axioms Polygon.Hexagon.Concrete.from_entries
#print axioms Polygon.Hexagon.Concrete.EntryData.generation
#print axioms Polygon.Capacity.SeriesInputs.hinge
#print axioms Polygon.CornerRate.Kernel.trace
#print axioms Polygon.CornerRate.Kernel.LocalKernel.expansion
#print axioms Polygon.CornerRate.Kernel.Identification.diagonal
#print axioms Polygon.Tail.marked_series
#print axioms Polygon.Tail.marked_estimates
#print axioms Polygon.Tail.marked_contours
#print axioms Polygon.Tail.physical_pieces
#print axioms Polygon.Tail.Physical.LipGraph.chain
#print axioms Polygon.Tail.Physical.graph
#print axioms Polygon.Tail.Physical.D_comp
#print axioms Polygon.Tail.Physical.pulled_scalar
#print axioms Polygon.Tail.Physical.d_ae
#print axioms Polygon.Tail.Fan.invert
#print axioms Polygon.Tail.Fan.glue
#print axioms Polygon.Tail.Fan.support
#print axioms Polygon.Tail.Fan.disjoint
#print axioms Polygon.Tail.Fan.crossing
#print axioms Polygon.Tail.Fan.triangle_cover
#print axioms Polygon.Tail.Fan.near_id
#print axioms Polygon.Tail.Fan.image_body
#print axioms Polygon.Tail.Fan.partitions
#print axioms Polygon.Tail.Physical.Tiling.forms
#print axioms Polygon.Tail.Physical.Tiling.integral
#print axioms Polygon.CornerRate.Kernel.WeakDirichlet.diagonal
#print axioms Polygon.CornerRate.Kernel.Dirichlet.localKernel
#print axioms Polygon.CornerRate.Kernel.identify
#print axioms Polygon.Hexagon.Concrete.Coordinates.of_rays
#print axioms Polygon.CornerRate.Kernel.translates_any
#print axioms Polygon.CornerRate.Kernel.segments_any
#print axioms Polygon.CornerRate.Kernel.open_survives
#print axioms Polygon.CornerRate.Kernel.closed_survives
#print axioms Polygon.CornerRate.Kernel.regular
#print axioms Polygon.CornerRate.Kernel.regular_family
#print axioms Polygon.CornerRate.Kernel.regular_diagonal
#print axioms Polygon.CornerRate.Kernel.regular_product
#print axioms Polygon.CornerRate.Kernel.Rows.trace_at
#print axioms Polygon.CornerRate.Kernel.Rows.expansion
#print axioms Polygon.CornerRate.Kernel.HeatEquation.diagonal
#print axioms Polygon.CornerRate.Kernel.annuli
#print axioms Polygon.CornerRate.Kernel.lebesgue
#print axioms Polygon.CornerRate.Kernel.layers
#print axioms Polygon.CornerRate.Kernel.osc_limit
#print axioms Polygon.CornerRate.Kernel.mass_limit
#print axioms Polygon.CornerRate.Kernel.initial_limit
#print axioms Polygon.CornerRate.Kernel.Represents.initial
#print axioms Polygon.CornerRate.Kernel.Evolution.diagonal
#print axioms Polygon.CornerRate.Kernel.no_touch
#print axioms Polygon.CornerRate.Kernel.time_continuous
#print axioms Polygon.CornerRate.Kernel.spatial_continuous
#print axioms Polygon.CornerRate.Kernel.killed_symm
#print axioms Polygon.CornerRate.Kernel.endpoint_integral
#print axioms Polygon.CornerRate.Kernel.mass_loss
#print axioms Polygon.CornerRate.Kernel.weakHeat_of_tests
#print axioms Polygon.CornerRate.Kernel.split_survival
#print axioms Polygon.CornerRate.Kernel.split_density
#print axioms Polygon.CornerRate.Kernel.Subdivision.reproduces
#print axioms Polygon.CornerRate.Kernel.diagonal_slope
#print axioms Polygon.CornerRate.Kernel.Reproduces.slope
#print axioms Polygon.CornerRate.Kernel.free_limit
#print axioms Polygon.CornerRate.Kernel.free_bound
#print axioms Polygon.CornerRate.Kernel.mean_swap
#print axioms Polygon.CornerRate.Kernel.InteriorLoss.compare
#print axioms Polygon.CornerRate.Kernel.Generator.derivative
#print axioms Polygon.CornerRate.Kernel.reproduces
#print axioms Polygon.CornerRate.Kernel.test_derivative
#print axioms Polygon.CornerRate.Kernel.nonneg_form
#print axioms Polygon.CornerRate.Kernel.form_limit
#print axioms Polygon.CornerRate.Kernel.energy_of_smooth_limit
#print axioms Polygon.CornerRate.Kernel.energy_of_lap_bound
#print axioms Polygon.CornerRate.Kernel.row_cost
#print axioms Polygon.CornerRate.Kernel.lap_bound
#print axioms Polygon.CornerRate.Kernel.row_energy
#print axioms Polygon.CornerRate.Kernel.evolution
#print axioms Polygon.CornerRate.Kernel.heat_diagonal
#print axioms Polygon.Tail.area_fan
#print axioms Polygon.Tail.area_segment
#print axioms Polygon.Tail.area_coeff
#print axioms Polygon.Tail.Fan.perimeter_sum
#print axioms Polygon.Tail.Fan.perimeter_analytic
#print axioms Polygon.Tail.Fan.normal_data
#print axioms Polygon.Tail.Fan.normal_cutoff
#print axioms Polygon.Tail.Fan.NormalData.edgeLength
#print axioms Polygon.Tail.Fan.NormalData.outward
#print axioms Polygon.CornerRate.Cyclic.mixed
#print axioms Polygon.Tail.Fan.NormalData.sample_mixed
#print axioms Polygon.CornerRate.Motion.fanSum_integrable
#print axioms Polygon.CornerRate.Motion.fan_bounds
#print axioms Polygon.Tail.marked_resolvent
#print axioms Polygon.Tail.arc_heat
#print axioms Polygon.Tail.arc_U
#print axioms Polygon.Tail.arc_terms
#print axioms Polygon.Tail.Arc.secant
#print axioms Polygon.Tail.Arc.smooth_constant
#print axioms Polygon.Tail.shape_terms
#print axioms Polygon.Tail.arc_straight
#print axioms Polygon.Tail.arc_sides
#print axioms Polygon.Tail.marked_arcs
#print axioms Polygon.physical_covers
#print axioms Polygon.Tail.Fan.angle_identify
#print axioms Polygon.Tail.Fan.angle_analytic
#print axioms Polygon.Tail.Fan.angleMean_invariant
#print axioms Polygon.Tail.Fan.angleCoeff_invariant
#print axioms Polygon.OrbitFactor.Invariants.triangle_dimension
#print axioms Polygon.OrbitFactor.selected_triangle_dimension
#print axioms Polygon.OrbitFactor.Low.linear_block_zero
#print axioms Polygon.OrbitFactor.Low.short_composition
#print axioms Polygon.OrbitFactor.Low.evaluate_row
#print axioms Polygon.OrbitFactor.Low.geometry_tests
#print axioms Polygon.Triangle.Shape.area_scale_coeff
#print axioms Polygon.Triangle.Shape.perimeter_scale_coeff
#print axioms Polygon.Triangle.Shape.angle_scale_coeff
#print axioms Polygon.Triangle.Shape.sum_shear
#print axioms Polygon.Triangle.Shape.perimeter_coeff23
#print axioms Polygon.Triangle.Shape.area_coeff23
#print axioms Polygon.Triangle.Shape.angle_coeff23
#print axioms Polygon.OrbitFactor.Low.triangle_span_test
#print axioms Polygon.OrbitFactor.Low.triangle_inputs
#print axioms Polygon.triangle_generation
#print axioms Polygon.OrbitFactor.Invariants.square_dimension
#print axioms Polygon.OrbitFactor.selected_square_dimension
#print axioms Polygon.OrbitFactor.Quad.rowEquiv_single
#print axioms Polygon.Square.Selected.unique
#print axioms Polygon.Square.Selected.isolated
#print axioms Polygon.Square.Sine.orthogonal
#print axioms Polygon.Square.Sine.complete
#print axioms Polygon.Square.Sine.tensor_orthogonal
#print axioms Polygon.Square.Sine.tensor_complete
#print axioms Polygon.Square.Domain.coords_volume
#print axioms Polygon.Square.Domain.wave_lipschitz
#print axioms Polygon.Square.Domain.mode_embed
#print axioms Polygon.Square.Domain.weak_of_classical
#print axioms Polygon.Square.Domain.mode_weak
#print axioms Polygon.Square.Domain.mode_orthogonal
#print axioms Polygon.Square.Domain.mode_complete
#print axioms Polygon.Square.System.exists_index
#print axioms Polygon.Square.System.not_simple
#print axioms Polygon.Square.System.resolution
#print axioms Polygon.Square.System.not_triple
#print axioms Polygon.Square.System.doublet
#print axioms Polygon.Square.square_doublet
#print axioms Polygon.Square.square_resolution
#print axioms Polygon.Square.start_spec
#print axioms Polygon.Square.System.normSine_dense
#print axioms Polygon.Square.System.expansion
#print axioms Polygon.Square.ratio_bound
#print axioms Polygon.Square.System.multiplier_summable
#print axioms Polygon.Square.System.reduced_series
#print axioms Polygon.Square.System.reduced_eval
#print axioms Polygon.Square.System.reduced_weak
#print axioms Polygon.Square.resonance_zero
#print axioms Polygon.Square.System.second_diag
#print axioms Polygon.Square.System.second_mix
#print axioms Polygon.Square.Domain.mode_grad
#print axioms Polygon.Square.Domain.mode_dx
#print axioms Polygon.Square.Domain.mode_dy
#print axioms Polygon.Square.Domain.load_mode
#print axioms Polygon.Square.Domain.exchange_wave
#print axioms Polygon.Square.Domain.stretch_doublet
#print axioms Polygon.Square.Domain.stretch_integral
#print axioms Polygon.Square.Domain.source_wave
#print axioms Polygon.Square.Domain.source_mode
#print axioms Polygon.Square.Domain.D₀
#print axioms Polygon.Square.Domain.direct_diag
#print axioms Polygon.Square.Domain.direct_mixed
#print axioms Polygon.Square.Domain.direct_expansion
#print axioms Polygon.Square.Domain.shear_doublet
#print axioms Polygon.Square.Domain.sourceLoad_mode
#print axioms Polygon.Square.Domain.swapLoad_mode
#print axioms Polygon.Square.Domain.directional_parts
#print axioms Polygon.Square.Domain.firstForm_mode
#print axioms Polygon.Square.Domain.firstForm_coeff
#print axioms Polygon.Square.Domain.firstMass_zero
#print axioms Polygon.Square.Domain.firstForm_zero
#print axioms Polygon.Square.Domain.response_weak
#print axioms Polygon.Square.Domain.responseY_weak
#print axioms Polygon.Square.Domain.diagonal_eq
#print axioms Polygon.Square.Domain.coupling_eq
#print axioms Polygon.Square.Domain.half_difference
#print axioms Polygon.Square.Domain.response_first
#print axioms Polygon.Square.Domain.responseY_first
#print axioms Polygon.Square.Domain.diagonal_formula
#print axioms Polygon.Square.Domain.coupling_formula
#print axioms Polygon.Square.MatrixSplit.Spectrum.formula
#print axioms Polygon.Square.MatrixSplit.Family.analyticAt
#print axioms Polygon.Square.MatrixSplit.Family.coefficients
#print axioms Polygon.Square.MatrixSplit.Family.fourth_limit
#print axioms Polygon.OrbitFactor.Quad.HasRow.quadratic
#print axioms Polygon.OrbitFactor.Quad.Coordinates.diagonal
#print axioms Polygon.OrbitFactor.Quad.Coordinates.cross
#print axioms Polygon.OrbitFactor.Quad.even_normalize
#print axioms Polygon.OrbitFactor.Quad.odd_normalize
#print axioms Polygon.OrbitFactor.Quad.Coordinates.even_split
#print axioms Polygon.OrbitFactor.Quad.Coordinates.odd_split
#print axioms Polygon.OrbitFactor.Quad.Physical.vertices
#print axioms Polygon.OrbitFactor.Quad.Physical.area_marked
#print axioms Polygon.OrbitFactor.Quad.Physical.paper_rows
#print axioms Polygon.OrbitFactor.Quad.Physical.paper_project
#print axioms Polygon.OrbitFactor.Quad.Physical.perimeter_row
#print axioms Polygon.OrbitFactor.Quad.Physical.coordinates
#print axioms Polygon.OrbitFactor.Quad.Physical.geometry
#print axioms Polygon.OrbitFactor.Quad.Physical.project_split
#print axioms Polygon.OrbitFactor.Quad.Physical.MatrixFamily.formula
#print axioms Polygon.OrbitFactor.Quad.Physical.MatrixFamily.even_frame
#print axioms Polygon.OrbitFactor.Quad.Physical.MatrixFamily.odd_frame
#print axioms Polygon.OrbitFactor.Quad.Physical.EvenFrame.row
#print axioms Polygon.OrbitFactor.Quad.Physical.OddFrame.row
#print axioms Polygon.OrbitFactor.Quad.Physical.Frames.rows
#print axioms Polygon.OrbitFactor.Quad.Physical.bilinear_images
#print axioms Polygon.OrbitFactor.Quad.Physical.map_images
#print axioms Polygon.OrbitFactor.Quad.Physical.homeo
#print axioms Polygon.OrbitFactor.Quad.Physical.jacobian
#print axioms Polygon.OrbitFactor.Quad.Physical.density_positive
#print axioms Polygon.OrbitFactor.Quad.Physical.substitution
#print axioms Polygon.OrbitFactor.Quad.Physical.graph_pullback
#print axioms Polygon.OrbitFactor.Quad.Physical.weak_forms
#print axioms Polygon.OrbitFactor.Quad.Physical.distortion
#print axioms Polygon.OrbitFactor.Quad.Weighted.expansion
#print axioms Polygon.OrbitFactor.Quad.Weighted.fourth_limit
#print axioms Polygon.OrbitFactor.Quad.Weighted.project
#print axioms Polygon.OrbitFactor.Quad.Weighted.even_profile
#print axioms Polygon.OrbitFactor.Quad.Weighted.odd_profile
#print axioms Polygon.OrbitFactor.Quad.Weighted.jet_limit
#print axioms Polygon.OrbitFactor.Quad.Weighted.jet_mem
#print axioms Polygon.OrbitFactor.Quad.Weighted.splitting_project
#print axioms Polygon.OrbitFactor.Quad.Weighted.matrix_symm
#print axioms Polygon.OrbitFactor.Quad.Weighted.matrix_value
#print axioms Polygon.OrbitFactor.Quad.Weighted.Limits.even_row
#print axioms Polygon.OrbitFactor.Quad.Weighted.Limits.odd_row
#print axioms Polygon.OrbitFactor.Quad.Weighted.Limits.rows
#print axioms Polygon.Square.Domain.responseUV_weak
#print axioms Polygon.Square.Domain.effective_half
#print axioms Polygon.Square.Domain.effective_even
#print axioms Polygon.Square.Domain.effective_odd
#print axioms Polygon.Square.Domain.effectiveMatrix_symm
#print axioms Polygon.Square.Domain.effectiveMatrix_half
#print axioms Polygon.Square.Domain.effectiveMatrix_odd
#print axioms Polygon.Square.Domain.effectiveMatrix_even
#print axioms Polygon.Square.System.reduced_bound
#print axioms Polygon.Square.System.reduced_defect
#print axioms Polygon.Square.System.complement_bound
#print axioms Polygon.Square.System.complement_limit
#print axioms Polygon.Square.MatrixSplit.similarity_limit
#print axioms Polygon.Square.MatrixSplit.residual_limit
#print axioms Polygon.Square.MatrixSplit.column_limit
#print axioms Polygon.OrbitFactor.Quad.Physical.full_graph
#print axioms Polygon.OrbitFactor.Quad.Physical.full_pull
#print axioms Polygon.OrbitFactor.Quad.Physical.normalized_spectrum
#print axioms Polygon.OrbitFactor.Quad.Physical.generalized_spectrum
#print axioms Polygon.OrbitFactor.Quad.Physical.moving_mode
#print axioms Polygon.Square.Domain.affine_diag
#print axioms Polygon.Square.Domain.affine_cross
#print axioms Polygon.Square.Domain.squareForm_bound
#print axioms Polygon.Square.Domain.squareForm_apply
#print axioms Polygon.Square.Domain.squareForm_integrable
#print axioms Polygon.Square.Domain.squareForm_add
#print axioms Polygon.Square.Domain.squareForm_mul
#print axioms Polygon.Square.Domain.base_pencil_eq_integral
#print axioms Polygon.Square.Domain.firstOperator_apply
#print axioms Polygon.Square.Domain.secondOperator_apply
#print axioms Polygon.Square.Domain.perturbation_forms
#print axioms Polygon.Square.Domain.firstForm_eq_integral
#print axioms Polygon.Square.Domain.secondForm_eq_integral
#print axioms Polygon.Square.MatrixSplit.quasi_limit
#print axioms Polygon.Square.MatrixSplit.weak_corrector_limit
#print axioms Polygon.Square.MatrixSplit.quasi_weighted_limit
#print axioms Polygon.Square.MatrixSplit.weak_defect_limit
#print axioms Polygon.Square.MatrixSplit.quasi_form_limit
#print axioms Polygon.Square.System.quasi_selected_limit
#print axioms Polygon.OrbitFactor.Quad.Weighted.columns
#print axioms Polygon.OrbitFactor.Quad.Weighted.density_eq
#print axioms Polygon.OrbitFactor.Quad.Weighted.half
#print axioms Polygon.OrbitFactor.Quad.Weighted.expansion_entries
#print axioms Polygon.OrbitFactor.Quad.Weighted.form_control
#print axioms Polygon.OrbitFactor.Quad.Weighted.mass_control
#print axioms Polygon.OrbitFactor.Quad.Weighted.pointwise
#print axioms Polygon.OrbitFactor.Quad.Weighted.expansion_pencil
#print axioms Polygon.OrbitFactor.Quad.Weighted.uniform_forms
#print axioms Polygon.OrbitFactor.Quad.Weighted.pair_spectrum
#print axioms Polygon.OrbitFactor.Quad.Weighted.correct_weak
#print axioms Polygon.OrbitFactor.Quad.Weighted.entries
#print axioms Polygon.OrbitFactor.Quad.Weighted.limits
#print axioms Polygon.OrbitFactor.Quad.Weighted.square_rows
#print axioms Polygon.RankInput.square
#print axioms Polygon.square_generation
#print axioms Polygon.Chart.vanishing_secant
#print axioms Polygon.Chart.polygon_local
#print axioms Polygon.Atlas.polygon_stability
#print axioms Polygon.LocalPolygonStability.finite
#print axioms Polygon.PolygonStability.finite
#print axioms Polygon.marked_polygon_stability
#print axioms Polygon.physical_polygon_stability
#print axioms Polygon.square_local_stability
#print axioms Polygon.square_local_finite
#print axioms Polygon.CornerRate.Polytope.regular_excludes_interval
#print axioms Polygon.CornerRate.Polytope.recorded_tie
#print axioms Polygon.CornerRate.Polytope.fan_card
#print axioms Polygon.CornerRate.Polytope.tangent_gap
#print axioms Polygon.CornerRate.Polytope.lower
#print axioms Polygon.CornerRate.Polytope.regular_of_count
#print axioms Polygon.NGon.enumerate
#print axioms Polygon.hull_limit
#print axioms Polygon.slope_limit
#print axioms Polygon.scaled_limit
#print axioms Polygon.isospectral_area_perimeter
#print axioms Polygon.regular_hull_rigidity
#print axioms Polygon.regular_hull_unique
#print axioms Polygon.polygon_localize
#print axioms Polygon.LocalPolygonStability.unrestricted
#print axioms Polygon.square_polygon_stability
#print axioms Polygon.square_finite
#print axioms Polygon.square_inverse
#print axioms Polygon.PhysicalRank.rank
#print axioms Polygon.physical_inverse
#print axioms Polygon.hexagon_polygon_stability
#print axioms Polygon.general_polygon_stability
#print axioms Polygon.Hexagon.Physical.data
#print axioms Polygon.Hexagon.Physical.generation
#print axioms Polygon.Hexagon.Physical.data_of_raw
#print axioms Polygon.CornerRate.Angle.SectorTrace.classical
#print axioms Polygon.CornerRate.Angle.AngularExpansion.classical
#print axioms Polygon.CornerRate.Angle.SectorDiagonal.classical
#print axioms Polygon.Capacity.BesselInputs.series
#print axioms Polygon.Capacity.BesselInputs.hinge
#print axioms Polygon.Capacity.Dirichlet.BesselData.series
#print axioms Polygon.CornerRate.Tight.centered_prod
#print axioms Polygon.CornerRate.Tight.combined_variance
#print axioms Polygon.CornerRate.Tight.split_cost
#print axioms Polygon.CornerRate.Cameron.lift_velocity
#print axioms Polygon.CornerRate.Cameron.double_upper
#print axioms Polygon.Hinge.Tent.FourBridge.square
#print axioms Polygon.Hinge.Tent.FourBridge.split_lift
#print axioms Polygon.Hinge.Tent.FourBridge.closed_upper
#print axioms Polygon.Hinge.Tent.FourBridge.paths_law
#print axioms Polygon.Hinge.Tent.FourBridge.upper
#print axioms Polygon.Hinge.Tent.FourBridge.gaussian_open
#print axioms Polygon.Hinge.Tent.FourBridge.law_mean
#print axioms Polygon.Hinge.Tent.FourBridge.small
#print axioms Polygon.Hinge.Tent.FourBridge.b_eq
#print axioms Polygon.Hinge.Tent.FourBridge.M_loop
#print axioms Polygon.Hinge.Tent.FourBridge.M_sq
#print axioms Polygon.Hinge.Tent.FourBridge.M_rest
#print axioms Polygon.Hinge.Tent.FourBridge.scalar_independent
#print axioms Polygon.Hinge.Tent.FourBridge.M_law
#print axioms Polygon.Hinge.Tent.FourBridge.M_interval
#print axioms Polygon.Hinge.Tent.FourBridge.midpoint
#print axioms Polygon.Hinge.Tent.FourBridge.joint_law
#print axioms Polygon.Hinge.Tent.FourBridge.independent
#print axioms Polygon.Hinge.Tent.FourBridge.mix_law
#print axioms Polygon.Hinge.Tent.FourBridge.projection
#print axioms Polygon.Hinge.Tent.FourBridge.pinned
#print axioms Polygon.Hinge.Tent.FourBridge.independent_product
#print axioms Polygon.Hinge.Tent.FourBridge.excursion
#print axioms Polygon.Hinge.Tent.FourBridge.scalar_tail
#print axioms Polygon.Hinge.Tent.FourBridge.scalar_ge
#print axioms Polygon.Hinge.Tent.FourBridge.W_norm
#print axioms Polygon.Hinge.Tent.FourBridge.supTest_bound
#print axioms Polygon.Hinge.Tent.FourBridge.supTest_law
#print axioms Polygon.Hinge.Tent.FourBridge.axis_norm
#print axioms Polygon.Hinge.Tent.FourBridge.point_norm
#print axioms Polygon.Hinge.Tent.FourBridge.direction_meas
#print axioms Polygon.Hinge.Tent.FourBridge.reflect_preserving
#print axioms Polygon.Hinge.Tent.FourBridge.joint
#print axioms Polygon.CornerRate.Kernel.row_test_swap
#print axioms Polygon.CornerRate.Kernel.Rows.coeff_add
#print axioms Polygon.CornerRate.Kernel.Rows.pointwise
#print axioms Polygon.CornerRate.Kernel.Rows.pointwise_kernel
#print axioms Polygon.CornerRate.Kernel.pointMode_ae
#print axioms Polygon.CornerRate.Kernel.pointwise_diagonal
#print axioms Polygon.SideKernel.bridge_values
#print axioms Polygon.Strict.local_helmholtz
#print axioms Polygon.Capacity.BoundaryInputs.bessel
#print axioms Polygon.Capacity.BoundaryInputs.hinge
#print axioms Polygon.Capacity.SectorInputs.bessel
#print axioms Polygon.Capacity.PlanarInputs.bessel
#print axioms Polygon.Capacity.ModeInputs.sector
#print axioms Polygon.Hexagon.Graded.actual_grading
#print axioms Polygon.Hexagon.Graded.numbers_represent
#print axioms Polygon.Hexagon.Graded.finite_data
#print axioms Polygon.Hexagon.Physical.distinct
#print axioms Polygon.Hexagon.Physical.weighted_value
#print axioms Polygon.CornerRate.Sector.semigroup
#print axioms Polygon.CornerRate.Sector.GaussianModes.expansion
#print axioms Polygon.CornerRate.Sector.Propagation.modes
#print axioms Polygon.PathData.physical
#print axioms Polygon.polygon_inverse_of_paths
#print axioms Polygon.concrete_inverse
#print axioms Polygon.CornerRate.Sector.Caloric.solution
#print axioms Polygon.CornerRate.Sector.pulse_lap
#print axioms Polygon.CornerRate.Sector.packet_caloric
#print axioms Polygon.CornerRate.Sector.propagation
#print axioms Polygon.CornerRate.Sector.classical_polygon
#print axioms Polygon.Hexagon.Graded.residues
#print axioms Polygon.Hexagon.Graded.specializes
#print axioms Polygon.Hexagon.Graded.data_final
#print axioms Polygon.Hexagon.Graded.actual
#print axioms Polygon.Hexagon.Graded.generation
#print axioms Polygon.Hexagon.Packet.Estimates.bounds
#print axioms Polygon.Hexagon.Packet.Estimates.generation
#print axioms Polygon.Capacity.Corner.actual_small
#print axioms Polygon.Capacity.CornerInputs.boundary
#print axioms Polygon.Capacity.CornerInputs.hinge
#print axioms Polygon.CornerRate.Kernel.spectral_fiber
#print axioms Polygon.CornerRate.Kernel.pointMode_fiber
#print axioms Polygon.CornerRate.Kernel.invariant_of_paths
#print axioms Polygon.CornerRate.Kernel.invariant_shift
#print axioms Polygon.CornerRate.Kernel.invariant_reflection
#print axioms Polygon.SideKernel.Traces.cont
#print axioms Polygon.SideKernel.Traces.matching
#print axioms Polygon.SideKernel.side_affine
#print axioms Polygon.SideKernel.side_shift
#print axioms Polygon.SideKernel.side_reflect
#print axioms Polygon.SideKernel.side_normal
#print axioms Polygon.SideKernel.Traces.symmetry
#print axioms Polygon.SideKernel.Traces.one
#print axioms Polygon.SideKernel.Traces.boundary
#print axioms Polygon.regular_inverse
#print axioms Polygon.triangle_stability
#print axioms Polygon.triangle_inverse
#print axioms Polygon.triangle_finite
#print axioms Polygon.hexagon_stability
#print axioms Polygon.WaveData.path
#print axioms Polygon.WaveData.small
#print axioms Polygon.WaveData.stability
#print axioms Polygon.trace_inverse
#print axioms Polygon.CornerRate.Sector.diagonal_series
#print axioms Polygon.CornerRate.Sector.sector_diagonal
#print axioms Polygon.CornerRate.Sector.wedge_diagonal
#print axioms Polygon.CornerRate.Sector.wedge_formula
#print axioms Polygon.Hinge.Tent.FourBridge.Conditioned.wedge
#print axioms Polygon.Hinge.Tent.FourBridge.positive_bridge
#print axioms Polygon.Hinge.Tent.FourBridge.positive_scaled
#print axioms Polygon.Hinge.Tent.FourBridge.positive_scaled_add
#print axioms Polygon.Hinge.Tent.FourBridge.cdf_inverse
#print axioms Polygon.Hinge.Tent.FourBridge.inverse_cdf
#print axioms Polygon.Hinge.Tent.FourBridge.cosine_integral
#print axioms Polygon.Hinge.Tent.FourBridge.oriented_law
#print axioms Polygon.Hinge.Tent.FourBridge.side_coordinates
#print axioms Polygon.Hinge.Tent.FourBridge.Conditioned.comparison
#print axioms Polygon.Hinge.Tent.FourBridge.PositiveBridge.conditioned
#print axioms Polygon.Hinge.Tent.FourBridge.windows_generate
#print axioms Polygon.Hinge.Tent.FourBridge.windows_ext
#print axioms Polygon.Hinge.Tent.FourBridge.FiniteBridge.positive_bridge_law
#print axioms Polygon.Hexagon.Packet.Inputs.bounds
#print axioms Polygon.Hexagon.Packet.Local.remainder
#print axioms Polygon.Strict.continuous_trace
#print axioms Polygon.Strict.continuous_extension
#print axioms Polygon.Capacity.ContinuousInputs.bessel
#print axioms Polygon.Capacity.ContinuousInputs.hinge
#print axioms Polygon.WaveEstimates.data
#print axioms Polygon.WaveEstimates.small
#print axioms Polygon.finite_bridge_inverse
#print axioms Polygon.Hinge.Tent.FourBridge.Scalar.split_law
#print axioms Polygon.Hinge.Tent.FourBridge.Scalar.recurse
#print axioms Polygon.Hinge.Tent.FourBridge.Scalar.measure_empty
#print axioms Polygon.Hinge.Tent.FourBridge.Scalar.recurse_real
#print axioms Polygon.Hinge.Tent.FourBridge.Radial.recurse_real
#print axioms Polygon.Hinge.Tent.FourBridge.Radial.recurse_integrable
#print axioms Polygon.Hinge.Tent.FourBridge.Radial.rotation
#print axioms Polygon.Hinge.Tent.FourBridge.Radial.split_law
#print axioms Polygon.Hinge.Tent.FourBridge.grid_induction
#print axioms Polygon.Hinge.Tent.FourBridge.transverse_window
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.act_preserving
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.cap_measure
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.cone_sections
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.cap_area
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.area
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.latitude_law
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.axial_density
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.tilted_law
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.weighted_integral
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.shell
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.polar
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.polar_on
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.shell_any
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.average_step
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.spherical_identity
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.meridian
#print axioms Polygon.Hinge.Tent.FourBridge.Spherical.sampled_surface
#print axioms Polygon.Hinge.Tent.FourBridge.finite_law
#print axioms Polygon.Hinge.Tent.FourBridge.positive_law
#print axioms Polygon.Hinge.Tent.FourBridge.conditioned
#print axioms Polygon.Hinge.Tent.FourBridge.polygon_comparison
#print axioms Polygon.Hinge.Tent.FourBridge.wedge_formula
#print axioms Polygon.Strict.weak_decay
#print axioms Polygon.Strict.weak_lipschitz
#print axioms Polygon.Capacity.Dirichlet.Family.uniform_modes
#print axioms Polygon.Capacity.Dirichlet.Family.continuous_modes
#print axioms Polygon.Capacity.HelmInputs.hinge
#print axioms Polygon.Hexagon.Packet.Patches.bounds
#print axioms Polygon.Hexagon.Packet.Expansion.bounds
#print axioms Polygon.WaveBounds.data
#print axioms Polygon.WaveBounds.small
#print axioms Polygon.boundary_inverse
#print axioms Polygon.Hexagon.Packet.mode_discs
#print axioms Polygon.Hexagon.Packet.Expansion.closed
#print axioms Polygon.Hexagon.Packet.Patches.closed
#print axioms Polygon.Capacity.Dirichlet.Basis.orient_mean
#print axioms Polygon.Capacity.Dirichlet.Setting.mean_nonneg
#print axioms Polygon.CornerRate.Kernel.killed_pos
#print axioms Polygon.CornerRate.Kernel.ground_ne
#print axioms Polygon.CornerRate.Kernel.ground_product_pos
#print axioms Polygon.CornerRate.Kernel.ground_orientation
#print axioms Polygon.CornerRate.Kernel.pointMode_lipschitz
#print axioms Polygon.CornerRate.Kernel.pointMode_continuous
#print axioms Polygon.SideKernel.Extension.amplitude_ne
#print axioms Polygon.SideKernel.Extension.lead
#print axioms Polygon.WaveRemainders.data
#print axioms Polygon.WaveRemainders.small
#print axioms Polygon.regularity_inverse
#print axioms Polygon.Tail.Physical.recover
#print axioms Polygon.Tail.Physical.weak_expansion
#print axioms Polygon.Tail.Physical.weak_ground
#print axioms Polygon.CornerRate.Kernel.strict_mean
#print axioms Polygon.CornerRate.Kernel.positive_representative
#print axioms Polygon.Strict.Helm.reflection
#print axioms Polygon.Strict.Helm.prolong_smooth
#print axioms Polygon.SideKernel.extension
#print axioms Polygon.SideKernel.canonical_traces
#print axioms Polygon.SideKernel.actual_ground
#print axioms Polygon.SideKernel.actual_weight
#print axioms Polygon.SideKernel.parametrized_value
#print axioms Polygon.SideKernel.Traces.planar_combo
#print axioms Polygon.SideKernel.planar_canonical
#print axioms Polygon.Capacity.Dirichlet.Family.outer_energy
#print axioms Polygon.Capacity.Dirichlet.Family.mass_subsequence
#print axioms Polygon.Capacity.Dirichlet.Family.weak_limit
#print axioms Polygon.Capacity.Dirichlet.Family.away
#print axioms Polygon.Capacity.Dirichlet.lip_mass_limit
#print axioms Polygon.Capacity.Dirichlet.Setting.weak_mean
#print axioms Polygon.Capacity.Dirichlet.Setting.scalar_positive
#print axioms Polygon.Capacity.Dirichlet.Family.mass_orth
#print axioms Polygon.Capacity.Dirichlet.Setting.limiting_basis
#print axioms Polygon.Capacity.Dirichlet.LimitModes.sign
#print axioms Polygon.Capacity.Dirichlet.LimitModes.expands
#print axioms Polygon.Capacity.Dirichlet.LimitModes.rep_ae
#print axioms Polygon.Capacity.Dirichlet.LimitModes.dot
#print axioms Polygon.Capacity.Dirichlet.LimitModes.rotates
#print axioms Polygon.Capacity.Dirichlet.Setting.converging
#print axioms Polygon.Capacity.Dirichlet.Converging.ground_pos
#print axioms Polygon.Capacity.Dirichlet.Converging.boundary
#print axioms Polygon.Capacity.Dirichlet.Converging.toModes
#print axioms Polygon.Hexagon.Packet.Quadratic.actual_phase
#print axioms Polygon.Hexagon.Packet.Quadratic.transform_det
#print axioms Polygon.Hexagon.Packet.Charts.closed
#print axioms Polygon.Hexagon.Packet.average_error
#print axioms Polygon.Hexagon.Packet.Propagation.remainder
#print axioms Polygon.Hexagon.Packet.Windows.expansion
#print axioms Polygon.Hexagon.Packet.Windows.closed
#print axioms Polygon.MovingEstimates.helm
#print axioms Polygon.moving_inverse
#print axioms Polygon.moving_small
#print axioms Polygon.moving_hexagon
#print axioms Polygon.moving_estimates
#print axioms Polygon.SideKernel.Edge.normal_uniform
#print axioms Polygon.SideKernel.Edge.grad
#print axioms Polygon.SideKernel.Edge.target
#print axioms Polygon.SideKernel.Edge.patch
#print axioms Polygon.SideKernel.Edge.panels
#print axioms Polygon.SideKernel.Edge.compatible
#print axioms Polygon.low_order_inverse
#print axioms Polygon.near_triangle_convex
#print axioms Polygon.near_square_convex
#print axioms Polygon.wave_inverse
#print axioms Polygon.general_wave_inverse
#print axioms Polygon.convex_three_four
#print axioms Polygon.convex_high_order
#print axioms Polygon.OrbitMark.Closing.CyclicArms.retained
#print axioms Polygon.OrbitMark.Closing.CyclicArms.pair
#print axioms Polygon.OrbitMark.Closing.CyclicArms.product_junction
#print axioms Polygon.Transfer.BandProof.cyclic
#print axioms Polygon.Transfer.BandProof.prefixes
#print axioms Polygon.Transfer.Ray.Realized.unique
#print axioms Polygon.Transfer.CircuitFamily.Approximation.bounds
#print axioms Polygon.Transfer.BandFormula.words
#print axioms Polygon.Hexagon.Packet.Localizations.expansion
#print axioms Polygon.Hexagon.Packet.Localizations.closed
#print axioms Polygon.Transfer.Shear.length_square
#print axioms Polygon.Hexagon.Packet.Strict.LocalKernels.angular
#print axioms Polygon.Hexagon.Packet.Strict.LocalKernels.rate
#print axioms Polygon.Transfer.Shear.strict_joint
#print axioms Polygon.Transfer.Shear.no_period
#print axioms Polygon.Transfer.Shear.force_pieces
#print axioms Polygon.Transfer.Shear.period_square
#print axioms Polygon.OrbitMark.Closing.CyclicArms.Nested.positions
#print axioms Polygon.OrbitMark.Closing.CyclicArms.Nested.signs
#print axioms Polygon.OrbitMark.Closing.CyclicArms.Nested.sum_invariant
#print axioms Polygon.OrbitMark.Closing.CyclicArms.signed_arms
#print axioms Polygon.OrbitMark.Closing.pole_saturation
#print axioms Polygon.Transfer.LabelData.Arrangement.prod_factor
#print axioms Polygon.Transfer.LabelData.Arrangement.actual_product
#print axioms Polygon.Transfer.LabelData.Arrangement.physical_weight
#print axioms Polygon.Transfer.BandProof.labelled
#print axioms Polygon.Transfer.ClearAt.inv
#print axioms Polygon.Transfer.ClearAt.sum
#print axioms Polygon.Transfer.ClearAt.prod
#print axioms Polygon.Transfer.Shear.Prefix.extend
#print axioms Polygon.Transfer.Shear.Prefix.specialize
#print axioms Polygon.Transfer.Shear.Prefix.continue_moment
#print axioms Polygon.Transfer.Shear.Selection.arguments
#print axioms Polygon.Transfer.Shear.Selection.forced
#print axioms Polygon.Transfer.Shear.Selection.excludes
#print axioms Polygon.Transfer.Shear.Prefix.selection
#print axioms Polygon.Transfer.Shear.Label.Motion.first
#print axioms Polygon.Transfer.NormalForm.StrictWindow.integral
#print axioms Polygon.Transfer.NormalForm.Propagation.remainder
#print axioms Polygon.Transfer.NormalForm.Propagation.approximation
#print axioms Polygon.Transfer.NormalForm.Windows.approximation
#print axioms Polygon.Hexagon.Packet.Strict.terminal_gradient
#print axioms Polygon.Hexagon.Packet.Strict.Clearance.rate
#print axioms Polygon.Hexagon.Packet.Strict.Exterior.rate
#print axioms Polygon.Hexagon.Packet.Strict.smooth_inverse
#print axioms Polygon.Hexagon.Packet.Strict.smooth_mask
#print axioms Polygon.Hexagon.Packet.Strict.chart_bound
#print axioms Polygon.Hexagon.Packet.Partitions.localizations
#print axioms Polygon.Hexagon.Packet.Partitions.generation
#print axioms Polygon.Transfer.ClearAt.cone_weight
#print axioms Polygon.Transfer.ClearAt.diffraction_weight
#print axioms Polygon.Transfer.ClearAt.dual
#print axioms Polygon.Transfer.ClearAt.cotangent
#print axioms Polygon.Transfer.Shear.Label.clear_form
#print axioms Polygon.Transfer.Shear.Order.clear_product
#print axioms Polygon.Transfer.Shear.Order.clear_covector
#print axioms Polygon.Transfer.Shear.Order.continuation
#print axioms Polygon.Transfer.Shear.Prefix.physical
#print axioms Polygon.Transfer.Shear.Prefix.physical_family
#print axioms Polygon.Transfer.Shear.Order.LocalTrace.band
#print axioms Polygon.Transfer.Shear.Selection.recovery
#print axioms Polygon.Transfer.Shear.Order.Outside.first
#print axioms Polygon.Transfer.Shear.Order.Outside.second
#print axioms Polygon.Transfer.Shear.Order.double_residue
#print axioms Polygon.Transfer.NormalForm.PhysicalWindows.approximation
#print axioms Polygon.Transfer.NormalForm.Sobolev.major_le
#print axioms Polygon.Transfer.NormalForm.JetWindows.approximation
#print axioms Polygon.Hexagon.Packet.Itineraries.split
#print axioms Polygon.Hexagon.Packet.ClassifiedTraces.partitions
#print axioms Polygon.Hexagon.Packet.PhysicalCharts.localizations
#print axioms Polygon.Hexagon.Packet.PhysicalCharts.closed
#print axioms Polygon.Hexagon.Packet.PhysicalCharts.generation
#print axioms Polygon.Transfer.Shear.Order.Test.slide_avoid
#print axioms Polygon.Transfer.Shear.Order.Outside.sweep_first
#print axioms Polygon.Transfer.Shear.Order.Port.product
#print axioms Polygon.Transfer.Shear.Order.Lift.factor
#print axioms Polygon.Transfer.Shear.Order.Ports.initial
#print axioms Polygon.Transfer.Shear.Order.Ports.wrap
#print axioms Polygon.Transfer.Shear.Order.Compressed.extend
#print axioms Polygon.Transfer.Shear.Order.Segment.port
#print axioms Polygon.Transfer.Shear.Order.Segment.extend
#print axioms Polygon.Transfer.Shear.Order.Ends.wrap
#print axioms Polygon.Transfer.Shear.Order.Aligned.ports
#print axioms Polygon.Transfer.Shear.Order.Aligned.extend
#print axioms Polygon.Transfer.Shear.Order.StringOf.compress
#print axioms Polygon.Transfer.Shear.Order.StringOf.physical
#print axioms Polygon.Transfer.Shear.Order.StringOf.two
#print axioms Polygon.Transfer.Shear.Order.StringOf.propagation
#print axioms Polygon.Transfer.Shear.Order.Double.shifts
#print axioms Polygon.Transfer.Shear.Axis.no_split
#print axioms Polygon.Transfer.Shear.Axis.Pictures.readout
#print axioms Polygon.Transfer.NormalForm.joint_branch
#print axioms Polygon.Transfer.NormalForm.SmoothWindows.approximation
#print axioms Polygon.Transfer.NormalForm.Schedule.split
#print axioms Polygon.Transfer.NormalForm.LocalPropagation.approximation
#print axioms Polygon.Hexagon.Packet.Front.jump
#print axioms Polygon.Hexagon.Packet.Front.stationary_sum
#print axioms Polygon.Hexagon.Packet.Front.Parametrix.strict
#print axioms Polygon.Hexagon.Packet.Front.principal_local
#print axioms Polygon.Hexagon.Packet.Front.angular_average
#print axioms Polygon.Transfer.Shear.Order.legal.total
#print axioms Polygon.Transfer.Shear.Order.legal.orientation
#print axioms Polygon.Transfer.Shear.Order.StringOf.net
#print axioms Polygon.Transfer.Shear.Order.StringOf.removed
#print axioms Polygon.Transfer.Shear.Order.Segment.traversal
#print axioms Polygon.Transfer.Shear.Order.Segment.product
#print axioms Polygon.Transfer.Shear.Order.forward_chord
#print axioms Polygon.Transfer.Shear.Order.backward_chord
#print axioms Polygon.Transfer.Shear.Order.Segment.final_product
#print axioms Polygon.Transfer.Shear.Order.StringOf.terminal
#print axioms Polygon.Transfer.Shear.Order.last_avoid
#print axioms Polygon.Transfer.Shear.Order.final_regular
#print axioms Polygon.Transfer.Shear.Order.StringOf.approach
#print axioms Polygon.Transfer.Shear.Order.band_residues
#print axioms Polygon.Transfer.Shear.Catalog.residues
#print axioms Polygon.Transfer.Shear.Catalogs.bands
#print axioms Polygon.local_wave_inverse
#print axioms Polygon.local_wave_high
#print axioms Polygon.Transfer.Shear.Core.winding
#print axioms Polygon.Transfer.Shear.Core.arms
#print axioms Polygon.Transfer.Shear.Core.Layout.band
#print axioms Polygon.Transfer.Shear.Core.specialize
#print axioms Polygon.Transfer.Shear.Core.transverse_arm
#print axioms Polygon.Transfer.NormalForm.Schedule.equation_test
#print axioms Polygon.Transfer.NormalForm.Schedule.mode_test
#print axioms Polygon.Transfer.NormalForm.ShortPropagation.jets
#print axioms Polygon.Hexagon.Packet.Spectral.rapid_local
#print axioms Polygon.Hexagon.Packet.LocalCharts.localizations
#print axioms Polygon.Hexagon.Packet.LocalCharts.closed
#print axioms Polygon.Transfer.ClearAt.plane
#print axioms Polygon.Transfer.Shear.Label.vary_at
#print axioms Polygon.Transfer.Shear.Label.outer_zero
#print axioms Polygon.Transfer.Shear.Label.specialization
#print axioms Polygon.Transfer.Shear.Label.special_ne
#print axioms Polygon.Transfer.Shear.Label.clear_vary
#print axioms Polygon.Transfer.BandProof.integers
#print axioms Polygon.Transfer.BandProof.inner_grid
#print axioms Polygon.Transfer.Shear.Order.continue_inner
#print axioms Polygon.Transfer.Shear.Order.StringOf.inner_approach
#print axioms Polygon.Transfer.Shear.Order.inner_residues
#print axioms Polygon.Transfer.Shear.Order.StringOf.inner_result
#print axioms Polygon.Transfer.Shear.TwistCatalog.residues
#print axioms Polygon.Transfer.Shear.TwistCatalogs.bands
#print axioms Polygon.twist_wave_inverse
#print axioms Polygon.twist_wave_high
#print axioms Polygon.Hexagon.Packet.Energy.finite_speed
#print axioms Polygon.Hexagon.Packet.Spectral.finite_speed
#print axioms Polygon.Hexagon.Packet.Spectral.Gap.localCos_zero
#print axioms Polygon.Hexagon.Packet.Spectral.off_band
#print axioms Polygon.Hexagon.Packet.Spectral.blocked_zero
#print axioms Polygon.Hexagon.Packet.Itineraries.blocked_discrepancy
#print axioms Polygon.Transfer.NormalForm.CosinePropagation.short
#print axioms Polygon.Transfer.NormalForm.Schedule.local_wave_test
#print axioms Polygon.Transfer.Shear.Core.check_iff
#print axioms Polygon.Transfer.Shear.Core.checked_copy
#print axioms Polygon.Transfer.Shear.Order.trajectory
#print axioms Polygon.Transfer.Shear.Order.stable
#print axioms Polygon.Transfer.Shear.Selection.recovery_from_launch
#print axioms Polygon.Mirror.Cylinder.angular_second
#print axioms Polygon.Mirror.Cylinder.alternating_residual
#print axioms Polygon.Mirror.Cylinder.turned_formula
#print axioms Polygon.Mirror.Cylinder.turn_sum
#print axioms Polygon.Mirror.Cylinder.even_turns
#print axioms Polygon.Mirror.Cylinder.odd_turns
#print axioms Polygon.Mirror.Cylinder.centered_total
#print axioms Polygon.Mirror.Cylinder.even_lengths
#print axioms Polygon.Mirror.Cylinder.odd_lengths
#print axioms Polygon.Mirror.Cylinder.projection_eq
#print axioms Polygon.Mirror.Cylinder.spec_coordinates
#print axioms Polygon.Mirror.Cylinder.quadratic_side
#print axioms Polygon.Transfer.Shear.Label.extend_strip
#print axioms Polygon.Transfer.Shear.Label.normalize_special
#print axioms Polygon.Transfer.Shear.Label.side_row
#print axioms Polygon.Mirror.angular_mirrored
#print axioms Polygon.Transfer.Shear.Order.edgeG_frame
#print axioms Polygon.Transfer.Shear.Order.edgeG_copy
#print axioms Polygon.Transfer.Shear.Order.StringOf.reference_runs
#print axioms Polygon.Transfer.Shear.Order.StringOf.twist_alignment
#print axioms Polygon.Hexagon.Packet.Energy.Patch.compare
#print axioms Polygon.Transfer.NormalForm.Cone.setup
#print axioms Polygon.Transfer.NormalForm.Cone.Gate.uniform
#print axioms Polygon.Transfer.NormalForm.Cone.physical_eq
#print axioms Polygon.Transfer.NormalForm.Cone.Windows.jet
#print axioms Polygon.Transfer.NormalForm.Cone.Windows.patched
#print axioms Polygon.Transfer.Shear.Core.beam_deriv
#print axioms Polygon.Transfer.Shear.Core.beamRate_eq
#print axioms Polygon.Transfer.Shear.Core.ray_deriv
#print axioms Polygon.Transfer.Shear.Core.telescope
#print axioms Polygon.Transfer.Shear.Core.stairs_deriv
#print axioms Polygon.Transfer.Shear.Core.stairs_project
#print axioms Polygon.Transfer.Shear.Core.stairs_translation
#print axioms Polygon.Transfer.Shear.Core.stairs_vector
#print axioms Polygon.Transfer.Shear.Core.full_period
#print axioms Polygon.Transfer.Shear.Core.strip_of_printed
#print axioms Polygon.Transfer.Shear.Core.printed_winding
#print axioms Polygon.Transfer.Shear.Core.Layout.row_strip
#print axioms Polygon.Transfer.Shear.Core.Layout.side_formula
#print axioms Polygon.Transfer.Shear.Core.Layout.independent
#print axioms Polygon.Transfer.Shear.Core.Layout.retwist
#print axioms Polygon.Transfer.Shear.Core.Layout.integer_twists
#print axioms Polygon.Transfer.Shear.Core.many_templates
#print axioms Polygon.Transfer.Shear.Order.chordModel_form
#print axioms Polygon.Transfer.Shear.Order.StringOf.physical_alignment
#print axioms Polygon.Transfer.Shear.IntegerStrings.catalogs
#print axioms Polygon.Hexagon.Packet.Spectral.Agreement.of_points
#print axioms Polygon.Hexagon.Packet.Spectral.Agreement.cosine
#print axioms Polygon.Hexagon.Packet.Spectral.Agreement.localCos_eq
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.word_eq
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.corners
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.raw_reduction
#print axioms Polygon.Transfer.NormalForm.Cone.Legal.control
#print axioms Polygon.Transfer.NormalForm.Cone.prepare
#print axioms Polygon.Transfer.NormalForm.Cone.MovingWindows.jet
#print axioms Polygon.Transfer.NormalForm.Cone.MovingWindows.patched
#print axioms Polygon.Transfer.NormalForm.Cone.marked_near
#print axioms Polygon.Transfer.Shear.IntegerStrings.of_all
#print axioms Polygon.Transfer.Shear.Core.CylinderData.catalogs
#print axioms Polygon.cylinder_wave_high
#print axioms Polygon.cylinder_wave_inverse
#print axioms Polygon.Transfer.Shear.Axis.Fan.bounded
#print axioms Polygon.Transfer.Shear.Axis.Fan.Has.vertical
#print axioms Polygon.Transfer.Shear.Axis.canonical_reflects
#print axioms Polygon.Transfer.Shear.Axis.canonical_target
#print axioms Polygon.Transfer.Shear.Axis.canonical_double
#print axioms Polygon.Transfer.Shear.Axis.Atlas.break_at_first
#print axioms Polygon.Transfer.Shear.Axis.angular_ambiguity
#print axioms Polygon.Transfer.Shear.Axis.Atlas.isolated_bearing
#print axioms Polygon.Transfer.Shear.Core.FanTests.catalogs
#print axioms Polygon.Transfer.Shear.Core.Layout.possible_bearing
#print axioms Polygon.Transfer.NormalForm.Cone.shiftCut_exact
#print axioms Polygon.Transfer.NormalForm.Cone.source_eq
#print axioms Polygon.Transfer.NormalForm.Cone.target_eq
#print axioms Polygon.Transfer.NormalForm.Cone.siteIntegral_eq
#print axioms Polygon.Transfer.NormalForm.Cone.plan_at_midpoints
#print axioms Polygon.Transfer.NormalForm.Cone.SiteWindows.moving
#print axioms Polygon.Transfer.NormalForm.Sectors.half_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.uniform_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.half_reduction
#print axioms Polygon.fan_wave_high
#print axioms Polygon.fan_wave_inverse
#print axioms Polygon.Transfer.Shear.Label.available
#print axioms Polygon.Transfer.Shear.bearing_index
#print axioms Polygon.Transfer.Shear.Billiard.unit_gap
#print axioms Polygon.Transfer.Shear.Billiard.length_two
#print axioms Polygon.Transfer.Shear.Billiard.direct
#print axioms Polygon.Transfer.Shear.Billiard.short_step
#print axioms Polygon.Transfer.Shear.Billiard.short_bearing
#print axioms Polygon.Transfer.Shear.Label.launch
#print axioms Polygon.Transfer.Shear.Label.launch_of_shift
#print axioms Polygon.Transfer.Shear.Axis.canonical_available
#print axioms Polygon.Transfer.Shear.Axis.direct_available
#print axioms Polygon.Transfer.Shear.Axis.canonical_ray
#print axioms Polygon.Transfer.NormalForm.Sectors.smooth_setup
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.live_split
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.sector_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.RegionModels.assemble
#print axioms Polygon.Transfer.NormalForm.Sectors.RegionWindows.sectors
#print axioms Polygon.Transfer.NormalForm.Sectors.RegionWindows.approximation
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.sector_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Region.heat_identity
#print axioms Polygon.Hexagon.Packet.Spectral.Region.wall_kernel
#print axioms Polygon.Transfer.Shear.SameProng.distance
#print axioms Polygon.Transfer.Shear.Label.copy_of_base
#print axioms Polygon.Transfer.Shear.Label.FromShort.copy
#print axioms Polygon.Transfer.Shear.Core.Layout.copy_length
#print axioms Polygon.Transfer.Shear.Core.Layout.copy_angles
#print axioms Polygon.Transfer.Shear.Core.Layout.word_bound
#print axioms Polygon.Transfer.Shear.Core.Layout.finite_tests
#print axioms Polygon.Transfer.Shear.Core.Layout.recover
#print axioms Polygon.Transfer.Shear.Billiard.axial_direct
#print axioms Polygon.Transfer.Shear.Billiard.launch_vector
#print axioms Polygon.Transfer.Shear.Axis.canonical_trajectory
#print axioms Polygon.Transfer.Shear.Axis.canonical_physical
#print axioms Polygon.Transfer.Shear.Axis.half_length
#print axioms Polygon.Transfer.Shear.Axis.Strips.Itinerary.casts.twist
#print axioms Polygon.Transfer.Shear.Axis.Strips.Itinerary.casts.untwist
#print axioms Polygon.Transfer.Shear.Axis.Strips.canonical_diagonal
#print axioms Polygon.Hexagon.Packet.Spectral.Region.wave_images
#print axioms Polygon.Hexagon.Packet.Spectral.Region.window_images
#print axioms Polygon.Hexagon.Packet.Spectral.Region.wave_rigid
#print axioms Polygon.Hexagon.Packet.Spectral.Region.Response.unique
#print axioms Polygon.Hexagon.Packet.Spectral.Region.sector_response
#print axioms Polygon.Hexagon.Packet.Spectral.Region.sector_window
#print axioms Polygon.Hexagon.Packet.Spectral.Region.sector_kernel
#print axioms Polygon.Hexagon.Packet.Spectral.Weierstrass.gaussian_unique
#print axioms Polygon.Transfer.NormalForm.Sectors.integral_eq
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.heat
#print axioms Polygon.Transfer.NormalForm.Sectors.inward_of_entry
#print axioms Polygon.Transfer.NormalForm.Sectors.tapered_integral
#print axioms Polygon.Transfer.NormalForm.Cone.kernel_reverse
#print axioms Polygon.Transfer.Shear.Across.undo
#print axioms Polygon.Transfer.Shear.Projected.base
#print axioms Polygon.Transfer.Shear.CutTable.down
#print axioms Polygon.Transfer.Shear.CutTable.inclined
#print axioms Polygon.Transfer.Shear.CutTable.untwist
#print axioms Polygon.Transfer.Shear.Core.Layout.every_test
#print axioms Polygon.Transfer.Shear.SameProng.grid
#print axioms Polygon.Transfer.Shear.Projected.framed
#print axioms Polygon.Transfer.Shear.CutTable.recut
#print axioms Polygon.Transfer.Shear.Core.Layout.physical_recovery
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.standard_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.hybrid_reduction
#print axioms Polygon.Transfer.Shear.Axis.Strips.local_physical
#print axioms Polygon.Transfer.Shear.Axis.Strips.LocalCharts.folds
#print axioms Polygon.CornerRate.Sector.besselSeries_eq
#print axioms Polygon.CornerRate.Sector.full_series
#print axioms Polygon.CornerRate.Angle.Sommerfeld.pole_unique
#print axioms Polygon.Hexagon.Packet.Spectral.Recovery.mass_lower
#print axioms Polygon.Transfer.Shear.Spelling.reduced_reduce
#print axioms Polygon.Transfer.Shear.Spelling.delete_pair
#print axioms Polygon.Transfer.Shear.Spelling.move_reduce
#print axioms Polygon.Transfer.Shear.Spelling.length
#print axioms Polygon.Transfer.Shear.Billiard.Pass.reduced
#print axioms Polygon.Transfer.Shear.Spelling.test_iff
#print axioms Polygon.Transfer.Shear.Label.trimmed_first
#print axioms Polygon.Transfer.Shear.Core.Layout.clean_recovery
#print axioms Polygon.Transfer.Shear.Core.Layout.routes
#print axioms Polygon.Transfer.Shear.Core.Layout.route_twists
#print axioms Polygon.Transfer.Shear.Core.Routed.catalogs
#print axioms Polygon.routed_wave_inverse
#print axioms Polygon.routed_wave_high
#print axioms Polygon.CornerRate.Angle.sommerfeld
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.wave_formula
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.block_formula
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.route_limit
#print axioms Polygon.Transfer.NormalForm.Sectors.BesselWindows.regions
#print axioms Polygon.Transfer.NormalForm.Sectors.BesselWindows.approximation
#print axioms Polygon.Transfer.Shear.Axis.Strips.Tiling.physical
#print axioms Polygon.Transfer.Shear.Axis.Strips.Room.neighbor_speed
#print axioms Polygon.Transfer.Shear.Order.LocalTrace.band_first
#print axioms Polygon.Transfer.Shear.start_ray
#print axioms Polygon.Transfer.Shear.Across.forward
#print axioms Polygon.Transfer.Shear.CutTable.generate
#print axioms Polygon.Transfer.Shear.Label.exists_launch
#print axioms Polygon.Transfer.Shear.Label.actual
#print axioms Polygon.Transfer.Shear.Label.Starts.iff_word
#print axioms Polygon.Transfer.Shear.Label.Starts.equal_trim
#print axioms Polygon.CornerRate.Angle.Sommerfeld.angular_laplace
#print axioms Polygon.CornerRate.Angle.Sommerfeld.diffraction_front
#print axioms Polygon.CornerRate.Angle.Sommerfeld.diffraction_sum
#print axioms Polygon.CornerRate.Angle.Geometric.geometric_limit
#print axioms Polygon.CornerRate.Angle.Geometric.approximate
#print axioms Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has.joins
#print axioms Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has.wall_test
#print axioms Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has.aligned
#print axioms Polygon.Transfer.Shear.Axis.Strips.RegularTiles.Has.adjacent
#print axioms Polygon.Transfer.Shear.Spelling.clean_fixed
#print axioms Polygon.Transfer.Shear.length_pair
#print axioms Polygon.Transfer.Shear.same_derivative
#print axioms Polygon.Transfer.Shear.Label.Replacement.first
#print axioms Polygon.Transfer.Shear.Core.Tile.marks
#print axioms Polygon.Transfer.Shear.Core.wall_rate
#print axioms Polygon.Transfer.Shear.Core.path_rate
#print axioms Polygon.Transfer.Shear.Core.rates_iff
#print axioms Polygon.Transfer.Shear.Label.Marked.first
#print axioms Polygon.Transfer.Shear.Core.Layout.genuine_routes
#print axioms Polygon.Transfer.Shear.Core.Layout.shot_twists
#print axioms Polygon.Transfer.Shear.Core.ShotData.catalogs
#print axioms Polygon.trajectory_wave_high
#print axioms Polygon.trajectory_wave_inverse
#print axioms Polygon.Transfer.Shear.Billiard.Bounces.finish
#print axioms Polygon.Transfer.Shear.Axis.Strips.opposite_clear
#print axioms Polygon.Transfer.Shear.Axis.Strips.folds
#print axioms Polygon.Transfer.Shear.Axis.Strips.Scan.itinerary
#print axioms Polygon.Transfer.Shear.Axis.Strips.Scan.launch_split
#print axioms Polygon.CornerRate.Sector.retarded_pair_heat
#print axioms Polygon.CornerRate.Sector.retarded_bound
#print axioms Polygon.CornerRate.Angle.Sommerfeld.testing_unique_complex
#print axioms Polygon.Hexagon.Packet.Spectral.Region.anti_heat_identity
#print axioms Polygon.CornerRate.Angle.Sommerfeld.diffractiveWave_heat
#print axioms Polygon.CornerRate.Angle.Sommerfeld.geometricWave_heat
#print axioms Polygon.Transfer.Shear.Axis.physical_leg
#print axioms Polygon.Transfer.Shear.Axis.physical_piece
#print axioms Polygon.Transfer.Shear.Axis.Strips.Scan.reads
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.projected
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.launch_info
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.first_wall
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.align
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.cross
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.traverse
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.count
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.choose_exit
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.advance
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.ready
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.full
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.route
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.flow
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.direct
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.double_fold
#print axioms Polygon.Hexagon.Packet.Spectral.Region.retarded_eq
#print axioms Polygon.Hexagon.Packet.Spectral.Region.retarded_window
#print axioms Polygon.Hexagon.Packet.Spectral.Region.realize_window
#print axioms Polygon.Hexagon.Packet.Spectral.Region.physical_wave
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.physical_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Window.term_decay
#print axioms Polygon.Hexagon.Packet.Spectral.Window.coeff_decay
#print axioms Polygon.CornerRate.Sector.Test.weak_formula
#print axioms Polygon.Transfer.NormalForm.Sectors.Setup.pulse_split
#print axioms Polygon.Transfer.NormalForm.Sectors.PulseWindows.regions
#print axioms Polygon.Transfer.NormalForm.Sectors.PulseWindows.approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.PulseWindows.word
#print axioms Polygon.Transfer.Shear.cutTable
#print axioms Polygon.Transfer.Shear.Label.unique_launch
#print axioms Polygon.Transfer.Shear.Label.physical_launch
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.positive_cut
#print axioms Polygon.Transfer.Shear.Axis.Strips.Sector.choose
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.track_period
#print axioms Polygon.Transfer.Shear.Axis.Strips.Wrap.return_word
#print axioms Polygon.Transfer.Shear.Core.Arms.blocks_period
#print axioms Polygon.Transfer.Shear.Core.Arms.row_period
#print axioms Polygon.Transfer.Shear.Core.Arms.row_test
#print axioms Polygon.Transfer.Shear.Core.Arms.side_test
#print axioms Polygon.Transfer.Shear.Core.Arms.large_test
#print axioms Polygon.Transfer.Shear.Core.Arms.small_test
#print axioms Polygon.Transfer.NormalForm.Sectors.PulseWindows.bessel
#print axioms Polygon.Transfer.Shear.Core.Layout.PulseTest.shot
#print axioms Polygon.Transfer.Shear.Core.PulseData.shots
#print axioms Polygon.Hexagon.Packet.Spectral.Window.spatial_sum
#print axioms Polygon.Hexagon.Packet.Spectral.Window.replacement
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.spatial_reduction
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.compare
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.direct_rapid
#print axioms Polygon.Transfer.NormalForm.Cone.stable_gap
#print axioms Polygon.CornerRate.Sector.Test.action_primary
#print axioms Polygon.pulse_wave_inverse
#print axioms Polygon.pulse_wave_high
#print axioms Polygon.Transfer.Shear.Billiard.Intercepts.trajectory
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.row
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.large
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.small
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.side_long
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.side_seam
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.chord_frames
#print axioms Polygon.Transfer.Shear.Core.Arms.Track.side_frames
#print axioms Polygon.Transfer.Shear.Core.Arms.side_begin
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_begin
#print axioms Polygon.Transfer.Shear.Core.Arms.side_end
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_end
#print axioms Polygon.Transfer.Shear.Core.Arms.side_track
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_track
#print axioms Polygon.Transfer.Shear.Core.Arms.side_launch
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_launch
#print axioms Polygon.Transfer.Shear.Core.Arms.side_fits
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_fits
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_walk
#print axioms Polygon.Transfer.Shear.Core.Arms.side_walk
#print axioms Polygon.Transfer.Shear.Core.Arms.side_slope
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_slope
#print axioms Polygon.Transfer.Shear.Core.Arms.gain_five
#print axioms Polygon.Transfer.Shear.Core.Arms.height_split
#print axioms Polygon.Transfer.Shear.Core.Arms.margins
#print axioms Polygon.Transfer.Shear.Core.Arms.large_gates
#print axioms Polygon.Transfer.Shear.Core.Arms.small_gates
#print axioms Polygon.Transfer.Shear.Core.Arms.side_gate
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.path_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.word_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Window.trace_cyclic
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.compare_product
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.compare_sites
#print axioms Polygon.arm_wave_inverse
#print axioms Polygon.arm_wave_high
#print axioms Polygon.Transfer.Shear.Core.Arms.side_realized
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_realized
#print axioms Polygon.Transfer.Shear.Core.Arms.physicalWords_spec
#print axioms Polygon.Transfer.Shear.Core.Arms.twists
#print axioms Polygon.Transfer.Shear.Core.Arms.PulseData.catalogs
#print axioms Polygon.Transfer.Shear.Core.Arms.first
#print axioms Polygon.Transfer.Shear.Core.Arms.labels_trajectory
#print axioms Polygon.Transfer.Shear.Core.Arms.routes
#print axioms Polygon.Transfer.Shear.Core.Arms.Varies.period
#print axioms Polygon.Transfer.Shear.Core.Arms.copies_develop
#print axioms Polygon.Transfer.Shear.Core.Arms.side_period
#print axioms Polygon.Transfer.Shear.Core.Arms.chord_period
#print axioms Polygon.Transfer.Shear.Core.Arms.long_iso
#print axioms Polygon.Transfer.Shear.Core.Arms.short_iso
#print axioms Polygon.Transfer.Shear.Core.Arms.side_turns
#print axioms Polygon.Transfer.Shear.Core.Arms.large_turns
#print axioms Polygon.Transfer.Shear.Core.Arms.small_turns
#print axioms Polygon.Hexagon.Packet.Spectral.Region.weak_band
#print axioms Polygon.Hexagon.Packet.Spectral.Window.smooth_decay
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.arc
#print axioms Polygon.Transfer.NormalForm.Cone.Plan.Matched.windows
#print axioms Polygon.Transfer.NormalForm.Cone.Plan.Matched.arc
#print axioms Polygon.spatial_wave_high
#print axioms Polygon.spatial_wave_inverse
#print axioms Polygon.Transfer.Shear.Order.Approximate.band_first
#print axioms Polygon.Transfer.Shear.Core.Arms.CircuitData.catalogs
#print axioms Polygon.Transfer.Shear.Core.Arms.SpatialData.catalogs
#print axioms Polygon.Transfer.Shear.Core.Arms.no_gliding
#print axioms Polygon.Transfer.Shear.Core.Arms.isolated_window
#print axioms Polygon.Transfer.Shear.Billiard.free_gap
#print axioms Polygon.Transfer.Shear.Billiard.piece_gap
#print axioms Polygon.Transfer.Shear.Billiard.NearTable.count
#print axioms Polygon.Transfer.Shear.Billiard.NearTable.minimum
#print axioms Polygon.Transfer.Shear.Billiard.Sweep.terminal_chart
#print axioms Polygon.Transfer.Shear.Core.Routes.inward
#print axioms Polygon.Transfer.Shear.entry_back
#print axioms Polygon.Transfer.NormalForm.Sectors.fine_layouts
#print axioms Polygon.Transfer.NormalForm.Sectors.compact_walks
#print axioms Polygon.Transfer.NormalForm.Sectors.equal_intervals
#print axioms Polygon.Transfer.NormalForm.Sectors.slab_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.Valid.window
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.Valid.kernels
#print axioms Polygon.Transfer.NormalForm.Sectors.Confined.trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.refine_cover
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.rapid_split
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.cost
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.rapid_loop
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exact_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.miss_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.reduced_split
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.compare
#print axioms Polygon.Transfer.NormalForm.Sectors.SpatialTests.approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.candidate_cover
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exclude
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.localize
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.uniform_away
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.uniform_sheets
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.RegularMiss.box
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.early_finite
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.PhysicalOff.moving
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.obtuse_indices
#print axioms Polygon.Transfer.NormalForm.Cone.Plan.Matched.principal
#print axioms Polygon.Transfer.NormalForm.Cone.Plan.Matched.average_rate
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Rapid.rate
#print axioms Polygon.Transfer.NormalForm.Cone.Grazing.lag_rapid
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Family.slab_trace
#print axioms Polygon.Hexagon.Packet.Spectral.Charts.loop_reduction
#print axioms Polygon.Hexagon.Packet.Spectral.Region.waveKernel_rapid
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Kernels.trace
#print axioms Polygon.Hexagon.Packet.Spectral.Window.loop_integral
#print axioms Polygon.Hexagon.Packet.Spectral.Window.frequency_swap
#print axioms Polygon.Hexagon.Packet.Spectral.Window.loop_rapid_bound
#print axioms Polygon.Hexagon.Packet.Spectral.Window.thread_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.obtuse_zero
#print axioms Polygon.Transfer.NormalForm.Sectors.screen_away
#print axioms Polygon.Transfer.NormalForm.Sectors.flight_iff
#print axioms Polygon.Transfer.NormalForm.Sectors.split_tips
#print axioms Polygon.Transfer.NormalForm.Sectors.flight_closed
#print axioms Polygon.Transfer.NormalForm.Sectors.tip_gap
#print axioms Polygon.Transfer.NormalForm.Sectors.clear_flights
#print axioms Polygon.Transfer.NormalForm.Sectors.wallWord_mem
#print axioms Polygon.Transfer.NormalForm.Sectors.misses_front
#print axioms Polygon.Transfer.NormalForm.Sectors.closed_distance
#print axioms Polygon.Transfer.NormalForm.Sectors.flight_screen
#print axioms Polygon.Transfer.NormalForm.Sectors.not_flights
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.localize_flights
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.clear_localize
#print axioms Polygon.Transfer.NormalForm.Sectors.clear_meshes
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.integrand_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.grouped_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.clear_support
#print axioms Polygon.Transfer.NormalForm.Sectors.corner_cutoff
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.isolated_partition
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.expand
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.localized_isolated
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.flight_test
#print axioms Polygon.Transfer.NormalForm.Sectors.Subdivision.nonstationary
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pi_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.ordered_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.joint
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.localized_joint
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.amplitude_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.density_factor
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.transient_error
#print axioms Polygon.Transfer.NormalForm.Sectors.localizedTime_error
#print axioms Polygon.Transfer.Shear.Billiard.StationaryArc.developed
#print axioms Polygon.Transfer.Shear.Billiard.StationaryArc.distance
#print axioms Polygon.Transfer.Shear.Billiard.CriticalLoop.unfold_return
#print axioms Polygon.Transfer.Shear.Billiard.stationary_gap
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.grazing_away
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.grazing_sheets
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.apex_sheets
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.all_sheets
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.planar_residue
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.planar_sheet
#print axioms Polygon.Hexagon.Packet.Spectral.Temporal.pulse_decay
#print axioms Polygon.Hexagon.Packet.Spectral.Temporal.waveKernel_eq
#print axioms Polygon.Hexagon.Packet.Spectral.Temporal.envelope_bound
#print axioms Polygon.Hexagon.Packet.Spectral.Temporal.off_tube
#print axioms Polygon.Hexagon.Packet.Spectral.Temporal.integral_error

-- Finite heat observations, moving cuts and the fixed-time exponent obstruction.
#print axioms Polygon.heat_exponent_obstruction
#print axioms Polygon.HeatSample.ae_secants
#print axioms Polygon.HeatSample.ae_basis
#print axioms Polygon.HeatSample.local_heat
#print axioms Polygon.triangle_heat_three
#print axioms Polygon.square_heat_seven
#print axioms Polygon.triangle_heat_three_ae
#print axioms Polygon.square_heat_seven_ae
#print axioms Polygon.rank_heat_generic
#print axioms Polygon.LocalHeat.finite
#print axioms Polygon.LocalHeat.exponent
#print axioms Polygon.HeatSample.physical_cut_limits
#print axioms Polygon.HeatSample.physical_sector_cost
#print axioms Polygon.HeatSample.four_obstruction
#print axioms Polygon.HeatSample.cut_local
#print axioms Polygon.HeatSample.convex_of_cost
#print axioms Polygon.HeatSample.augment_heat
#print axioms Polygon.HeatSample.from_moments
#print axioms Polygon.HeatSample.heat_limit
#print axioms Polygon.HeatSample.locate
#print axioms Polygon.HeatSample.extend_times
#print axioms Polygon.HeatSample.short_locate
#print axioms Polygon.Transfer.NormalForm.Sectors.exterior_reduction
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.observed_exterior
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exterior_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.gate_isolated
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_chain
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.unrestricted_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.selected_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.spaced_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.select_expand
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.unspaced_zero
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.far_support
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.erase
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.masked_support
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.expand_weight
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.localized_duration
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.localized_resolved
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.symbol_regular
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.weighted_grouped
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exterior_duration
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.isolated_duration
#print axioms Polygon.Transfer.NormalForm.Sectors.straight_window
#print axioms Polygon.Transfer.NormalForm.Sectors.planar_window
#print axioms Polygon.Transfer.NormalForm.Sectors.route_data
#print axioms Polygon.Transfer.NormalForm.Sectors.single_window
#print axioms Polygon.Transfer.Shear.Billiard.Contacts.pass
#print axioms Polygon.Transfer.Shear.Billiard.Contacts.physical
#print axioms Polygon.Transfer.Shear.Billiard.Contacts.reduce
#print axioms Polygon.Transfer.Shear.Billiard.ContactArc.physical
#print axioms Polygon.Transfer.Shear.Billiard.ContactArc.develop
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.planar_sheets
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.planeAmplitude_smooth
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.distance_derivatives
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Panel.radial_derivatives
#print axioms Polygon.Hexagon.Packet.Spectral.Window.layers_chain
#print axioms Polygon.Hexagon.Packet.Spectral.Window.layers_trace
#print axioms Polygon.Hexagon.Packet.Spectral.Window.layers_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.two_times
#print axioms Polygon.Transfer.NormalForm.Sectors.double_meshes
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.schedule_exists
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.schedule_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.merged_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.merge_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.encoded_chain
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.arrival_arc
#print axioms Polygon.Transfer.NormalForm.Sectors.cuts_valid
#print axioms Polygon.Transfer.NormalForm.Sectors.signed_rate
#print axioms Polygon.Transfer.Shear.ArmRecord.observations
#print axioms Polygon.Transfer.Shear.Billiard.ContactArc.record
#print axioms Polygon.Transfer.Shear.IsolatedWindow.exact_table
#print axioms Polygon.Transfer.Shear.IsolatedWindow.wave_record
#print axioms Polygon.Transfer.Shear.IsolatedWindow.count
#print axioms Polygon.Transfer.Shear.IsolatedWindow.arms
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.plane_symbol
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.semi_symbol
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.distance_symbol
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.semi_smooth
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.semi_phase
#print axioms Polygon.Hexagon.Packet.Spectral.Window.rotate_end
#print axioms Polygon.Hexagon.Packet.Spectral.Window.initial_rotate
#print axioms Polygon.Hexagon.Packet.Spectral.Window.width_bounds
#print axioms Polygon.Hexagon.Packet.Spectral.Window.packed
#print axioms Polygon.Hexagon.Packet.Spectral.Window.cyclic_schedule
#print axioms Polygon.Hexagon.Packet.Spectral.Window.TraceError.trans
#print axioms Polygon.Hexagon.Packet.Spectral.Window.TraceError.right
#print axioms Polygon.Hexagon.Packet.Spectral.Window.TraceError.left
#print axioms Polygon.Hexagon.Packet.Spectral.Window.TraceError.scalar
#print axioms Polygon.Hexagon.Packet.Spectral.Window.propagate_error
#print axioms Polygon.Hexagon.Packet.Spectral.Window.slot_error
#print axioms Polygon.Hexagon.Packet.Spectral.Window.schedule_error
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Merge.trace_absolute
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Merge.combine
#print axioms Polygon.Hexagon.Packet.Spectral.Window.smooth_trace_absolute
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exterior_regular
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exterior_apply
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.moving_plateau
#print axioms Polygon.Transfer.NormalForm.Sectors.failed_flight
#print axioms Polygon.Transfer.NormalForm.Sectors.timed_cover
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_cost
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.exclude_slot
#print axioms Polygon.Transfer.NormalForm.Sectors.simultaneous_meshes
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.discarded_slot
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pruned_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.localized_scalar_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.represented_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.alternatives
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_joint_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_pi
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_joint
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.merged_expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.two_times_expanded
#print axioms Polygon.Transfer.NormalForm.Sectors.slotFrequency_diagonal
#print axioms Polygon.Transfer.NormalForm.Sectors.TimedFlights.flight_test
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.timed_arrival
#print axioms Polygon.Transfer.NormalForm.Sectors.SampledCycle.identify
#print axioms Polygon.Transfer.NormalForm.Sectors.SampledCycle.uniform_margin
#print axioms Polygon.Transfer.NormalForm.Sectors.ordered_clock_gap
#print axioms Polygon.Transfer.NormalForm.Sectors.Reflection.translate
#print axioms Polygon.Transfer.Shear.Billiard.TimedLoop.unfold_return
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Slice.planar_pass
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Schedule.duration_sum
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Schedule.length_le
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Schedule.tests_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.represented_integrals
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_formula
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_box_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_slice
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.outer_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.image_slice
#print axioms Polygon.Transfer.NormalForm.Sectors.weighted_direction
#print axioms Polygon.Transfer.NormalForm.Sectors.HasVariation.positive
#print axioms Polygon.Transfer.NormalForm.Sectors.HasVariation.site
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.pair_alternatives
#print axioms Polygon.Transfer.NormalForm.Sectors.RapidSite.moving
#print axioms Polygon.Transfer.NormalForm.Sectors.sliding_of_good
#print axioms Polygon.Transfer.NormalForm.Sectors.HasVariation.uniform
#print axioms Polygon.Transfer.NormalForm.Sectors.Sliding.interior
#print axioms Polygon.Transfer.NormalForm.Sectors.Sliding.moving
#print axioms Polygon.Transfer.NormalForm.Sectors.Sliding.wall_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Reflection.transmit
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.compact_reference
#print axioms Polygon.Transfer.NormalForm.Sectors.uniform_reference
#print axioms Polygon.Transfer.NormalForm.Sectors.resolved_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.thin_band
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.timed_images
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.sliding_images
#print axioms Polygon.Transfer.NormalForm.Sectors.norm_doublePulse
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.direct_walls
#print axioms Polygon.Transfer.NormalForm.Sectors.InteriorWall.signed
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Slice.wall_pass
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Slice.norm_timed
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Slice.compact_pairs
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.Slice.Good.moving
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.image_pair_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.signed_inner
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.signed_image_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_reflections
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.product_approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.prepare
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.DirectSlot.rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.control
#print axioms Polygon.Transfer.NormalForm.Sectors.direct_accuracy
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_dichotomy
#print axioms Polygon.Transfer.NormalForm.Sectors.separated_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.tip_error
#print axioms Polygon.Transfer.NormalForm.Sectors.corner_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.located_near
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.partition
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.arc
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.duration
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.count
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.identify
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mixed_image_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_mixed
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mixed_direct_filter
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.prepare_mixed
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.sparse_elapsed
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.radial_domains
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.MeetsTip.plans
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.radial_pos
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.changes
#print axioms Polygon.Transfer.NormalForm.Sectors.Reference.mixed_control
#print axioms Polygon.Transfer.NormalForm.Sectors.mixed_accuracy
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mixed_sum_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.place_tips
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.mixed_localization
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.radial
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.classify
#print axioms Polygon.Transfer.NormalForm.Sectors.assigned_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.average_swap
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.smooth_average
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.sector_scale
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.sector_exact
#print axioms Polygon.CornerRate.Sector.Radial.action_diffractive
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mixed_tick_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mixed_twins_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.RadialPatch.tick_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.radial_local
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.adjacent_elapsed
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.excess
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.strict_count
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Matches.open_visit
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Matches.physical
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.resolve_plan
#print axioms Polygon.Transfer.NormalForm.Sectors.strict_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.ray_pass
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.ray_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.cone_flat
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.cone_cone
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.mixed_bounds
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.twin_bounds
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.flat_test
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.double_test
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.flat_response
#print axioms Polygon.Transfer.NormalForm.Sectors.Radial.double_response
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.near_pulse
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.actual_left
#print axioms Polygon.Transfer.NormalForm.Sectors.Beam.actual_right
#print axioms Polygon.CornerRate.Sector.Radial.angles_mass
#print axioms Polygon.CornerRate.Sector.Radial.paired_response
#print axioms Polygon.CornerRate.Sector.Radial.localized
#print axioms Polygon.CornerRate.Sector.Radial.tested_pass
#print axioms Polygon.CornerRate.Sector.Radial.radial_flat
#print axioms Polygon.CornerRate.Sector.Radial.radial_double
#print axioms Polygon.Transfer.NormalForm.Sectors.common_control
#print axioms Polygon.Transfer.NormalForm.Sectors.discard_before
#print axioms Polygon.Transfer.NormalForm.Sectors.discard_after
#print axioms Polygon.Transfer.NormalForm.Sectors.discard_twins
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.twins_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.radial_control
#print axioms Polygon.Transfer.NormalForm.Sectors.radial_accuracy
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.stationary_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.stationary_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.ResolvedTerms.stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.stationary_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.shielded
#print axioms Polygon.Transfer.NormalForm.Sectors.shielded_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.retained_options
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.stationary_options
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.active_excess
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.active_leading
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.selected
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Placed.selected_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.selected_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.excess_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.leading_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.MidpointComparison.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.StationaryEstimates.approximation
#print axioms Polygon.Transfer.NormalForm.Cone.Legal.density_control
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.StrictBand.lagged
#print axioms Polygon.Transfer.Shear.Core.Arms.StationaryData.catalogs
#print axioms Polygon.stationary_wave_high
#print axioms Polygon.stationary_wave_inverse
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.chain_ofFn
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slotIntegral_eq
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.two_factors
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.clipped
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.trace_rotate
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.head_pair
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.pair
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.replacement
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.telescope
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.truncation
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.product_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.Truncation.bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.integral_rotate
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.closed_product
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.IntegralOp.restrict
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.Adjacent.input
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.Adjacent.output
#print axioms Polygon.Transfer.NormalForm.Sectors.Angular.marked
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slot_absorb
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.restricted_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.SlotTruncation.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.NeighborTest.truncate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.truncate_single
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.AngularSeparation.truncate
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.rotate_blocks
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.follow_uniform
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.follow_moving
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.schur_many
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.schur_word_many
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.schur
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.schur_word
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.density_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.radii
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.cauchy
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.time_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.off_time
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.localized
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.testedFront_gain
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.diffractive_bound
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.avoids
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.terminal
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Outside.separated
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.local_inner
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.resolution
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.pointwise
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.integral_coeff
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.pairing
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.resolve_packets
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.pair_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.norm_product
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.small_profile
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.scaled_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Overlap.product
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Unmatched.adjacent
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.dilate_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.clearance
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.norm_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.localization
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.initial_or_terminal
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.overlap_of_box
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.enclosed
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.far_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.far_reject
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.far_left
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.far_right
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Rapid.overlap
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.RapidSides.packets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.RapidTest.smooth
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.BearingTest.separation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.masked_gaps
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.SmoothBearingTest.separation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.SmoothBearingTest.truncate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.packet_cap
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.restricted_front
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.PacketSides.adjacent
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.outside_first
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.outside_last
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.slide_follow
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.Smooth.reject_adjoint
#print axioms Polygon.Transfer.NormalForm.Sectors.Layout.Smooth.gate_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.screen_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.marked_collars
#print axioms Polygon.Transfer.NormalForm.Sectors.CutOrder.passage_time
#print axioms Polygon.Transfer.NormalForm.Sectors.wall_symbol
#print axioms Polygon.Transfer.NormalForm.Sectors.tip_replacement
#print axioms Polygon.Transfer.NormalForm.Sectors.supportBox_legal
#print axioms Polygon.Transfer.NormalForm.Sectors.supportBox_polar
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.bare_symbol
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.bare_estimate
#print axioms Polygon.Transfer.Shear.Billiard.NearTable.safe_sweep
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Alternative.phases
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Transmits.terminal_phase
#print axioms Polygon.Transfer.Shear.Billiard.Angular.angleScreen_spec
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Screen.jets
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Screen.packet_jets
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Screen.lifted
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.lifted_passage
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.lifted_terminal
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.transport
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Packet.lift
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Envelope.decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Envelope.gain
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.direction_cost
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.center_cost
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_regular
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_split
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.split_frequency
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_fourier
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.reserve_small
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.shifted_large
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_gain
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.modulation_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.BallJets.envelope
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.BallJets.multiply
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.BallJets.zoom_mul
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.curved_uniform
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.gradient_center
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.band_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.rejected_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.tested_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.reverse_reject
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.SymbolAt.conjugate
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.band_cases
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.interiorEnvelope_supported
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.radial_interior
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.envelope_support
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.radial_pair
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.radial_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.clearance
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.ball_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.active_disk
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.initial_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.InitialBound.direct
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.InitialBound.adjoint
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.spatial_expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.spatial_tip
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.integrated_tip
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.arc_tip
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.leading_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.PinnedRapidTest.separation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.PinnedRapidTest.truncate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.PinnedRapidSides.adjacent
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.lifted_gaps
#print axioms Polygon.Transfer.NormalForm.Sectors.Wall.full_eq
#print axioms Polygon.Transfer.NormalForm.Sectors.Wall.amp_smooth
#print axioms Polygon.Transfer.NormalForm.Sectors.Wall.odd_left
#print axioms Polygon.Transfer.NormalForm.Sectors.Wall.odd_right
#print axioms Polygon.Transfer.NormalForm.Sectors.Wall.cover
#print axioms Polygon.Transfer.NormalForm.Sectors.supportBox_symbol
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Outside.interior_ball
#print axioms Polygon.Transfer.Shear.Billiard.Angular.Screen.band_cases
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.adjoint_kernel
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.rapid_input
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.rapid_output
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.rejected_empty
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.absorb_annulus
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.radial_average
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.packet_shift
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.diskPiece_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.drift_smooth
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.drift_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pinned_bounds
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.input_scalar
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.output_scalar
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.input_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.output_estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.single_symbol
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.leading_zero
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.inBandPass
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.cost_power
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.initial_pairs
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pair_reduction
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.PropagationTest.pinned
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.excess_of_propagation
#print axioms Polygon.Transfer.NormalForm.Sectors.supportBox_amplitude
#print axioms Polygon.Transfer.NormalForm.Sectors.radial_sections
#print axioms Polygon.Transfer.NormalForm.Sectors.Fine.even_family
#print axioms Polygon.Transfer.NormalForm.Sectors.EvenFamily.wall_disks
#print axioms Polygon.Transfer.NormalForm.Sectors.EvenFamily.gate_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.EvenFamily.valid
#print axioms Polygon.Transfer.Shear.Billiard.Angular.terminal_test
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.strict_amplitude
#print axioms Polygon.Transfer.NormalForm.Cone.Slab.StrictBand.thicken_to
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.interior_input
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.interior_adjoint
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.pinned_left
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.pinned_right
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.pinned_bound_left
#print axioms Polygon.Hexagon.Packet.Spectral.Window.Acts.pinned_bound_right
#print axioms Polygon.Hexagon.Packet.Spectral.Window.chi_integral
#print axioms Polygon.Hexagon.Packet.Spectral.Window.chi_left
#print axioms Polygon.Hexagon.Packet.Spectral.Window.chi_right
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.finite_bound
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.test_deriv
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.free_phase
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.Forced.finite
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.Forced.duhamel
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.momentum_away
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.velocity_exact
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.initial_gap
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.velocity_gap
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.localized_duhamel
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.mirror_twice
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.mirror_norm
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.mirror_mode
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.padded_symm
#print axioms Polygon.Hexagon.Packet.Spectral.Evolution.padded_reverse
#print axioms Polygon.Hexagon.Packet.Spectral.shrinking_cosine
#print axioms Polygon.Transfer.Shear.Billiard.Angular.terminal_packet
#print axioms Polygon.Transfer.Shear.Billiard.Angular.terminal_state
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_duhamel
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.reverse_duhamel
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_reverse
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.packet_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.envelope_packets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.folded_symbol
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.PacketJets.symbol_mul
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.fourier_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.localized_wave
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.cutoff_loss
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.travel
#print axioms Polygon.Transfer.NormalForm.Sectors.mobile_simultaneous_meshes
#print axioms Polygon.Transfer.NormalForm.Sectors.EvenFamily.gates
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.GateMask.packet_eq
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.GateMask.family_jets

/- Fixed measurements, sharpness, and the remaining wave estimates. -/
#print Polygon.FixedObservations
#print Polygon.InverseConclusions
#print Polygon.SpectralAt
#print Polygon.Pooled
#print Polygon.ExactRange
#print Polygon.FixedSpectrum
#print Polygon.HeatExperiment
#print Polygon.GlobalConvexHeat
#print Polygon.LocalConvexHeat
#print Polygon.Exponent
#print Polygon.Transfer.NormalForm.Sectors.HexImageComparison
#print Polygon.Transfer.NormalForm.Sectors.HexModels.LocalComparison
#print Polygon.Transfer.NormalForm.Sectors.HexModels.Coverage
#print Polygon.Transfer.NormalForm.Sectors.HexModels.ImageRates
#print Polygon.Transfer.NormalForm.Sectors.HexModelComparison
#print Polygon.Transfer.NormalForm.Sectors.HexTruncated
#print Polygon.Transfer.NormalForm.Sectors.AxisEstimates
#print Polygon.Transfer.NormalForm.Sectors.TruncatedEstimates
#print Polygon.Transfer.NormalForm.Sectors.Mesh.AxisComparison
#print Polygon.Transfer.NormalForm.Sectors.Mesh.AxisControl
#print Polygon.Transfer.NormalForm.Sectors.Mesh.TruncatedComparison
#print Polygon.Transfer.NormalForm.Sectors.Mesh.ExcessBounds
#print Polygon.Transfer.Shear.Core.Arms.AxisData
#print Polygon.Transfer.Shear.Core.Arms.TruncatedData
#check Polygon.low_complete
#check Polygon.triangle_exact_range
#check Polygon.square_exact_range
#check Polygon.low_spectrum_iff
#check Polygon.triangle_fixed
#check Polygon.square_fixed
#check Polygon.low_fixed
#check Polygon.rank_complete
#check Polygon.rank_fixed_spectrum
#check Polygon.rank_observations
#check Polygon.rank_heat_range
#check Polygon.rank_heat_convex
#check Polygon.triangle_heat_ten
#check Polygon.square_heat_fourteen
#check Polygon.HeatExperiment.finite
#check Polygon.GlobalConvexHeat.finite
#check Polygon.HeatExperiment.exact_range
#check Polygon.HeatExperiment.fixed
#check Polygon.HeatExperiment.joint
#check Polygon.Stability.fixed_localize
#check Polygon.fixed_spectrum
#check Polygon.canonical_fixed
#check Polygon.planar_fixed
#check Polygon.triangle_observations
#check Polygon.square_observations
#check Polygon.low_observations
#check Polygon.truncated_observations
#check Polygon.stationary_observations
#check Polygon.wave_observations
#check Polygon.heat_necessary
#check Polygon.pooled_necessary
#check Polygon.joint_corner_counterexample
#check Polygon.heat_corner_endpoint
#check Polygon.finite_corner_endpoint
#check Polygon.heat_corner_obstruction
#check Polygon.finite_corner_obstruction
#check Polygon.heat_corner_counterexample
#check Polygon.finite_corner_counterexample
#check Polygon.spatial_complete
#check Polygon.hexagon_complete
#check Polygon.near_hexagon_of_image_comparison
#check Polygon.near_hexagon_of_model_comparison
#check Polygon.near_hexagon_of_truncation
#check Polygon.HeatSample.first_from_pair
#check Polygon.HeatSample.index_from_heat
#check Polygon.HeatSample.compact_from_pair
#check Polygon.HeatSample.pair_selection
#check Polygon.HeatSample.locate_fibre
#check Polygon.HeatSample.separated_coefficients
#check Polygon.HeatSample.rigid_coefficients
#check Polygon.HeatSample.ThreeLimit.nodes
#check Polygon.HeatSample.ThreeLimit.append
#check Polygon.HeatSample.three_limit
#check Polygon.HeatSample.ThreeLimit.globalize
#check Polygon.HeatSample.ThreeLimit.experiment
#check Polygon.HeatSample.full_count
#check Polygon.HeatSample.area_perimeter_limit
#check Polygon.HeatSample.corner_bounded
#check Polygon.HeatSample.corner_upper
#check Polygon.HeatSample.Lower.path_upper
#check Polygon.HeatSample.Lower.mean_upper
#check Polygon.HeatSample.Lower.area_upper
#check Polygon.HeatSample.Lower.common_radii
#check Polygon.Capacity.Corner.sharp_model
#check Polygon.Sharp.Truncate.linear_cuts
#check Polygon.Sharp.Truncate.gap_factor
#check Polygon.Sharp.Truncate.expose
#check Polygon.Sharp.Truncate.cuts_near
#check Polygon.Sharp.Truncate.inv_shift
#check Polygon.Sharp.Truncate.kyFan
#check Polygon.Sharp.Truncate.shift
#check Polygon.Sharp.Truncate.capacity_cut
#check Polygon.Sharp.Truncate.estimate
#check Polygon.Sharp.Truncate.amplitude
#check Polygon.Sharp.Truncate.finite_bound
#check Polygon.Sharp.Truncate.sector_decay
#check Polygon.Sharp.Truncate.corner_spectrum
#check Polygon.Sharp.Truncate.mode_sup
#check Polygon.Sharp.Truncate.smooth_sup
#check Polygon.Sharp.Truncate.uniform_power
#check Polygon.Sharp.Truncate.uniform_decay
#check Polygon.Sharp.Truncate.heat_bound
#check Polygon.Sharp.Truncate.heat_single
#check Polygon.Hexagon.Packet.family_trajectory
#check Polygon.Hexagon.Packet.physical_order
#check Polygon.Hexagon.Packet.legs_forced_unrestricted
#check Polygon.Hexagon.Packet.segment_product_ne
#check Polygon.Hexagon.Packet.integer_forced
#check Polygon.Hexagon.Packet.AnchoredPath.exhaustive
#check Polygon.Transfer.NormalForm.WeightedChart.bound
#check Polygon.Transfer.NormalForm.Sectors.hex_leading_trace
#check Polygon.Transfer.NormalForm.Sectors.hex_truncated_trace
#check Polygon.Transfer.NormalForm.Sectors.hex_model_trace
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_three
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_strict
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_realization
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_circuit
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.HexRealization.unique
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.HexRealization.interior
#check Polygon.Transfer.NormalForm.Sectors.ThreeVisits.shielded
#check Polygon.Transfer.NormalForm.Sectors.ThreeVisits.physical
#check Polygon.Transfer.NormalForm.Sectors.ThreeVisits.models
#check Polygon.Transfer.NormalForm.Sectors.ThreeVisits.image_sum
#check Polygon.Transfer.NormalForm.Sectors.ThreeVisits.excess
#check Polygon.Transfer.NormalForm.Sectors.CornerCutoff.signed_mass
#check Polygon.Transfer.NormalForm.Sectors.HexModels.tag_spec
#check Polygon.Transfer.NormalForm.Sectors.HexModels.Coverage.multiplicity
#check Polygon.Transfer.NormalForm.Sectors.HexModels.LocalComparison.truncated
#check Polygon.Transfer.NormalForm.Sectors.HexModels.of_densities
#check Polygon.Transfer.NormalForm.Sectors.ImageDensity.of_charts
#check Polygon.Transfer.NormalForm.Sectors.HexTruncated.expansion
#check Polygon.Transfer.NormalForm.Sectors.HexImageComparison.expansion
#check Polygon.Transfer.NormalForm.Sectors.HexModelComparison.expansion
#check Polygon.Transfer.NormalForm.Sectors.Mesh.trace_truncation
#check Polygon.Transfer.NormalForm.Sectors.Mesh.truncated_integral
#check Polygon.Transfer.NormalForm.Sectors.Mesh.truncated_rate
#check Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_longitudinal
#check Polygon.Transfer.NormalForm.Sectors.Mesh.physical_coordinates
#check Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_minimum
#check Polygon.Transfer.NormalForm.Sectors.Mesh.sheet_rate
#check Polygon.Transfer.NormalForm.Sectors.Mesh.family_rate
#check Polygon.Transfer.NormalForm.Sectors.Mesh.AxisControl.trace
#check Polygon.Transfer.NormalForm.Sectors.Mesh.AxisComparison.truncated
#check Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.transported_pair
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.action_shift
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.seam_align
#check Polygon.Transfer.NormalForm.Sectors.CornerPlan.developed_strict
#check Polygon.Transfer.NormalForm.Sectors.Longitudinal.coordinates_preserving
#check Polygon.Transfer.NormalForm.Sectors.Longitudinal.coordinates_Q
#check Polygon.Transfer.NormalForm.Sectors.Longitudinal.common_coords
#check Polygon.Transfer.NormalForm.Sectors.Longitudinal.stationary_jet
#check Polygon.Transfer.NormalForm.Sectors.Longitudinal.scaled_rate
#check Polygon.Transfer.NormalForm.Sectors.Chain.energy
#check Polygon.Transfer.NormalForm.Sectors.Chain.pivot_product
#check Polygon.Transfer.NormalForm.Sectors.Chain.jacobian
#check Polygon.Transfer.NormalForm.Sectors.Chain.morse_det
#check Polygon.Transfer.NormalForm.Sectors.Chain.cancel_density
#check Polygon.Transfer.NormalForm.Sectors.Chain.phase_exact
#check Polygon.Transfer.NormalForm.Sectors.Chain.morse_analytic
#check Polygon.Transfer.NormalForm.Sectors.Chain.Positive.local_stationary
#check Polygon.Transfer.NormalForm.Sectors.Chain.transverse
#check Polygon.Transfer.NormalForm.Sectors.Chain.common_frequency
#check Polygon.Transfer.NormalForm.Sectors.AxisEstimates.truncated
#check Polygon.Transfer.NormalForm.Sectors.TruncatedEstimates.approximation
#check Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.travel_family
#check Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.state_jet_tail
#check Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.Windowed.CostAt.source_le
#check Polygon.Transfer.Shear.Core.Arms.TruncatedData.catalogs
#check Polygon.Transfer.Shear.Core.Arms.AxisData.truncated
#print axioms Polygon.low_complete
#print axioms Polygon.triangle_exact_range
#print axioms Polygon.square_exact_range
#print axioms Polygon.low_spectrum_iff
#print axioms Polygon.triangle_fixed
#print axioms Polygon.square_fixed
#print axioms Polygon.low_fixed
#print axioms Polygon.rank_complete
#print axioms Polygon.rank_fixed_spectrum
#print axioms Polygon.rank_observations
#print axioms Polygon.rank_heat_range
#print axioms Polygon.rank_heat_convex
#print axioms Polygon.triangle_heat_ten
#print axioms Polygon.square_heat_fourteen
#print axioms Polygon.HeatExperiment.finite
#print axioms Polygon.GlobalConvexHeat.finite
#print axioms Polygon.HeatExperiment.exact_range
#print axioms Polygon.HeatExperiment.fixed
#print axioms Polygon.HeatExperiment.joint
#print axioms Polygon.Stability.fixed_localize
#print axioms Polygon.fixed_spectrum
#print axioms Polygon.canonical_fixed
#print axioms Polygon.planar_fixed
#print axioms Polygon.triangle_observations
#print axioms Polygon.square_observations
#print axioms Polygon.low_observations
#print axioms Polygon.truncated_observations
#print axioms Polygon.stationary_observations
#print axioms Polygon.wave_observations
#print axioms Polygon.heat_necessary
#print axioms Polygon.pooled_necessary
#print axioms Polygon.joint_corner_counterexample
#print axioms Polygon.heat_corner_endpoint
#print axioms Polygon.finite_corner_endpoint
#print axioms Polygon.heat_corner_obstruction
#print axioms Polygon.finite_corner_obstruction
#print axioms Polygon.heat_corner_counterexample
#print axioms Polygon.finite_corner_counterexample
#print axioms Polygon.spatial_complete
#print axioms Polygon.hexagon_complete
#print axioms Polygon.near_hexagon_of_image_comparison
#print axioms Polygon.near_hexagon_of_model_comparison
#print axioms Polygon.near_hexagon_of_truncation
#print axioms Polygon.HeatSample.first_from_pair
#print axioms Polygon.HeatSample.index_from_heat
#print axioms Polygon.HeatSample.compact_from_pair
#print axioms Polygon.HeatSample.pair_selection
#print axioms Polygon.HeatSample.locate_fibre
#print axioms Polygon.HeatSample.separated_coefficients
#print axioms Polygon.HeatSample.rigid_coefficients
#print axioms Polygon.HeatSample.ThreeLimit.nodes
#print axioms Polygon.HeatSample.ThreeLimit.append
#print axioms Polygon.HeatSample.three_limit
#print axioms Polygon.HeatSample.ThreeLimit.globalize
#print axioms Polygon.HeatSample.ThreeLimit.experiment
#print axioms Polygon.HeatSample.full_count
#print axioms Polygon.HeatSample.area_perimeter_limit
#print axioms Polygon.HeatSample.corner_bounded
#print axioms Polygon.HeatSample.corner_upper
#print axioms Polygon.HeatSample.Lower.path_upper
#print axioms Polygon.HeatSample.Lower.mean_upper
#print axioms Polygon.HeatSample.Lower.area_upper
#print axioms Polygon.HeatSample.Lower.common_radii
#print axioms Polygon.Capacity.Corner.sharp_model
#print axioms Polygon.Sharp.Truncate.linear_cuts
#print axioms Polygon.Sharp.Truncate.gap_factor
#print axioms Polygon.Sharp.Truncate.expose
#print axioms Polygon.Sharp.Truncate.cuts_near
#print axioms Polygon.Sharp.Truncate.inv_shift
#print axioms Polygon.Sharp.Truncate.kyFan
#print axioms Polygon.Sharp.Truncate.shift
#print axioms Polygon.Sharp.Truncate.capacity_cut
#print axioms Polygon.Sharp.Truncate.estimate
#print axioms Polygon.Sharp.Truncate.amplitude
#print axioms Polygon.Sharp.Truncate.finite_bound
#print axioms Polygon.Sharp.Truncate.sector_decay
#print axioms Polygon.Sharp.Truncate.corner_spectrum
#print axioms Polygon.Sharp.Truncate.mode_sup
#print axioms Polygon.Sharp.Truncate.smooth_sup
#print axioms Polygon.Sharp.Truncate.uniform_power
#print axioms Polygon.Sharp.Truncate.uniform_decay
#print axioms Polygon.Sharp.Truncate.heat_bound
#print axioms Polygon.Sharp.Truncate.heat_single
#print axioms Polygon.Hexagon.Packet.family_trajectory
#print axioms Polygon.Hexagon.Packet.physical_order
#print axioms Polygon.Hexagon.Packet.legs_forced_unrestricted
#print axioms Polygon.Hexagon.Packet.segment_product_ne
#print axioms Polygon.Hexagon.Packet.integer_forced
#print axioms Polygon.Hexagon.Packet.AnchoredPath.exhaustive
#print axioms Polygon.Transfer.NormalForm.WeightedChart.bound
#print axioms Polygon.Transfer.NormalForm.Sectors.hex_leading_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.hex_truncated_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.hex_model_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_three
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_strict
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_realization
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.hex_circuit
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.HexRealization.unique
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.HexRealization.interior
#print axioms Polygon.Transfer.NormalForm.Sectors.ThreeVisits.shielded
#print axioms Polygon.Transfer.NormalForm.Sectors.ThreeVisits.physical
#print axioms Polygon.Transfer.NormalForm.Sectors.ThreeVisits.models
#print axioms Polygon.Transfer.NormalForm.Sectors.ThreeVisits.image_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.ThreeVisits.excess
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerCutoff.signed_mass
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.tag_spec
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.Coverage.multiplicity
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.LocalComparison.truncated
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.of_densities
#print axioms Polygon.Transfer.NormalForm.Sectors.ImageDensity.of_charts
#print axioms Polygon.Transfer.NormalForm.Sectors.HexTruncated.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.HexImageComparison.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModelComparison.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.trace_truncation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.truncated_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.truncated_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_longitudinal
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.physical_coordinates
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_minimum
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.sheet_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.family_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.AxisControl.trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.AxisComparison.truncated
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.transported_pair
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.action_shift
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.seam_align
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.developed_strict
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.coordinates_preserving
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.coordinates_Q
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.common_coords
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.stationary_jet
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.scaled_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.energy
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.pivot_product
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.jacobian
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.morse_det
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.cancel_density
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.phase_exact
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.morse_analytic
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.Positive.local_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.transverse
#print axioms Polygon.Transfer.NormalForm.Sectors.Chain.common_frequency
#print axioms Polygon.Transfer.NormalForm.Sectors.AxisEstimates.truncated
#print axioms Polygon.Transfer.NormalForm.Sectors.TruncatedEstimates.approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.travel_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.state_jet_tail
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.Windowed.CostAt.source_le
#print axioms Polygon.Transfer.Shear.Core.Arms.TruncatedData.catalogs
#print axioms Polygon.Transfer.Shear.Core.Arms.AxisData.truncated

/-! New local phase, packet and hexagon results. -/
#print Polygon.Transfer.NormalForm.Sectors.HexBlockComparison
#check Polygon.word_complete
#check Polygon.block_complete
#check Polygon.hexagon_block_complete
#check Polygon.Transfer.NormalForm.Sectors.Mesh.orbit_stationary
#check Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_screen_packet
#print axioms Polygon.word_complete
#print axioms Polygon.hexagon_word_complete
#print axioms Polygon.block_complete
#print axioms Polygon.hexagon_block_complete
#print axioms Polygon.near_hexagon_of_word_comparison
#print axioms Polygon.near_hexagon_of_block_comparison
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.root_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Square.normal_deriv
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Square.det_sq
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Square.inverse
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Inverse.density
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Inverse.recenter
#print axioms Polygon.Transfer.NormalForm.Sectors.Gram.Inverse.local_patch
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Spaced.exact_form
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Spaced.positive
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Spaced.patch
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.physical_patch
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.marginal_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.Drift.difference
#print axioms Polygon.Transfer.NormalForm.Sectors.Longitudinal.Drift.smooth
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.transport
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.estimates
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.moving
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.axis_smooth
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Patch.frozen
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_analytic
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.moving_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.hex_registered_model
#print axioms Polygon.Transfer.NormalForm.Sectors.HexCurve.Follows.open_samples
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.coverage
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.multiplicity
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.mass_pos_iff
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.witness
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.BlockRates.words
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.BlockRates.of_densities
#print axioms Polygon.Transfer.NormalForm.Sectors.HexBlockComparison.words
#print axioms Polygon.Transfer.NormalForm.Sectors.HexWordComparison.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.HexCurve.Follows.nonexpanding
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.perturbation
#print axioms Polygon.Transfer.NormalForm.Sectors.hexDensity_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.Moving.mass
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.Moving.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.shifted_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.HexModels.BlockRates.of_moving
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_tube
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_planar
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_band_seed
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.retained
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_inversion
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.momentum_field
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.tube_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.tube_position
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_tube_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_tube_position
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_tube_velocity
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_sweep_view
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.filtered_bounded
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.filtered_truncate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.localized_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.slide_variation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.slotPhase_variation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.axis_derivative
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.orbit_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.band_packet_gap
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.launch_L2
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.signal_tail
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.planar_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.planar_velocity_rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_gated_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.screen_gated_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.screen_paired_packet
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_screen_packet

-- Analytic generation, unrestricted Taylor degrees, sharpness and propagation.
#print Polygon.HeatSample.GeneratesGerms
#print Polygon.AnalyticGeneration
#print Polygon.Transfer.Shear.Core.Arms.AxisAt
#check Polygon.triangle_germs
#check Polygon.square_germs
#check Polygon.block_germs
#check Polygon.HeatJetSpan.axis_span_with_constants
#check Polygon.Sharp.Perimeter.perimeter_coefficient
#check Polygon.Sharp.Perimeter.heat_distinguishes
#check Polygon.Transfer.NormalForm.Sectors.Mesh.passage_packets
#print axioms Polygon.triangle_germs
#print axioms Polygon.square_germs
#print axioms Polygon.rank_germs
#print axioms Polygon.block_germs
#print axioms Polygon.HeatSample.minimal_card
#print axioms Polygon.HeatSample.indecomposable_equiv
#print axioms Polygon.HeatSample.indecomposable_dimension
#print axioms Polygon.HeatSample.germ_comp
#print axioms Polygon.HeatSample.ae_full_basis
#print axioms Polygon.HeatSample.observations_analytic
#print axioms Polygon.HeatSample.ae_germs
#print axioms Polygon.HeatSample.ae_germs_on
#print axioms Polygon.HeatSample.exists_germs_on
#print axioms Polygon.Sharp.Perimeter.perimeter_coefficient
#print axioms Polygon.Sharp.Perimeter.perimeter_distinguishes
#print axioms Polygon.Sharp.Perimeter.perimeter_from_heat
#print axioms Polygon.Sharp.Perimeter.heat_distinguishes
#print axioms Polygon.Transfer.Shear.Core.Arms.AxisAt.band
#print axioms Polygon.Transfer.BandAt.powers
#print axioms Polygon.HeatJetSpan.span_zero
#print axioms Polygon.HeatJetSpan.moment_zero
#print axioms Polygon.HeatJetSpan.open_span
#print axioms Polygon.HeatJetSpan.span_iff_detects
#print axioms Polygon.HeatJetSpan.span_of_bands
#print axioms Polygon.HeatJetSpan.axis_span
#print axioms Polygon.HeatJetSpan.axis_span_upto
#print axioms Polygon.HeatJetSpan.axis_span_with_constants
#print axioms Polygon.Transfer.Shear.Billiard.PhysicalSweep.split
#print axioms Polygon.Transfer.Shear.Billiard.PhysicalSweep.flat_after
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.ProfileDisk.combineCLM
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.ProfileDisk.rapid_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.filtered_bounded_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.packetCLM_injective
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Moving.view_from_fold
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_packet_for
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_family_ray
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.pass_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_screen_uniform
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.course_family_ray
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.screen_course
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.adjoint_front
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.retained_course
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.passage_packets

-- The trial-sine diameter inequality and the sharp transverse bound.
#check Polygon.two_mode_diameter
#check Polygon.two_mode_compact
#check Polygon.Trials.Slab.sharp_minimum_width
#print Polygon.Trials.Slab.minimumWidth
#print axioms Polygon.Trials.HalfWave.trial_mass
#print axioms Polygon.Trials.HalfWave.trial_energy
#print axioms Polygon.Trials.sine_test
#print axioms Polygon.Trials.Slab.average_mass
#print axioms Polygon.Trials.Slab.average_energy
#print axioms Polygon.Trials.Slab.good_shift
#print axioms Polygon.Trials.localize_slab
#print axioms Polygon.Trials.pair_bound
#print axioms Polygon.Trials.two_copies
#print axioms Polygon.Trials.chord_trial
#print axioms Polygon.Trials.Slab.sharp_width
#print axioms Polygon.Trials.Slab.minimumWidth_pos
#print axioms Polygon.Trials.Slab.width_lower
#print axioms Polygon.Trials.Slab.sharp_minimum_width
#print axioms Polygon.two_mode_diameter
#print axioms Polygon.sine_strip
#print axioms Polygon.two_mode_inputs
#print axioms Polygon.two_mode_compact

-- Physical shape jets on analytic curves.
#check Polygon.ShapeRate.curve_rate
#check Polygon.ShapeRate.curve_expansion
#check Polygon.ShapeRate.geometric_jet_span
#print Polygon.Tail.heatRemainder
#print Polygon.CornerRate.regularCut
#print Polygon.JetSpan.TraceExpansion
#print axioms Polygon.Tail.heatRemainder_analytic
#print axioms Polygon.Tail.line_rates
#print axioms Polygon.Tail.line_rate
#print axioms Polygon.Tail.line_rate_all
#print axioms Polygon.ShapeRate.coeff_curve_jet_of_le
#print axioms Polygon.ShapeRate.coeff_curve_jet
#print axioms Polygon.ShapeRate.jet_line_rate
#print axioms Polygon.ShapeRate.polygon_jet_expansion
#print axioms Polygon.ShapeRate.polygon_jet_span
#print axioms Polygon.ShapeRate.curve_functional
#print axioms Polygon.ShapeRate.curve_rate
#print axioms Polygon.ShapeRate.curve_expansion
#print axioms Polygon.ShapeRate.geometric_jet_span

-- Moving traces, smooth symbols, and conditional chart assembly.
#check Polygon.mobile_complete
#check Polygon.hexagon_mobile_complete
#print Polygon.Transfer.NormalForm.Sectors.ChartCover
#print Polygon.Transfer.NormalForm.Sectors.Mobile.Symbols
#print Polygon.Transfer.NormalForm.Sectors.Mesh.Overfull
#print Polygon.Transfer.Shear.Core.Arms.MobileData
#print Polygon.Transfer.NormalForm.Sectors.HexCover
#print axioms Polygon.mobile_complete
#print axioms Polygon.hexagon_mobile_complete
#print axioms Polygon.Transfer.CircuitFamily.frozen_error
#print axioms Polygon.Transfer.Shear.Core.Arms.MobileData.catalogs
#print axioms Polygon.Transfer.NormalForm.Sectors.ChartCover.approximation
#print axioms Polygon.Transfer.NormalForm.Sectors.HexCover.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.Coherent.Profile.view_scaled
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.passage_scaled
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.active_passage_pair
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.interior_factors
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_initial_pairs
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.mobile_slot_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.passage_actions
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.GateImages.folded
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.open_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.atlas
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Center.Valid.lead_bound
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Center.Valid.mass_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Piece.estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.band_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.observed_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.slot_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.slot_full
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.product_restricted
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.observed_pruned
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.observed_trimmed
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Overfull.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.registered_signed
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.signed_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.registered_density_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.amount_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.symbol_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.symbol_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.mobile_phase
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.travelling_phase
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.travelling_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.truncated_of_mobile_charts

-- Direct geometric excess estimate and physical registration.
#check Polygon.Transfer.NormalForm.Sectors.Mesh.Overfull.rate
#check Polygon.Transfer.NormalForm.Sectors.hexagon_registered_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.before_family_ray
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.actual_front_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.actual_back_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.lifted_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.screen_packet_jets
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.wall_screen_tail
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.screen_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Shielded.screen_actions
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.actual_screen_decay
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.backTest
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.back_pinned_reduction
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.back_adjacent
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.back_truncation
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.back_slot_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.ClearMesh.shrink
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.no_origin
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.measured_difference
#print axioms Polygon.Transfer.NormalForm.Sectors.hexagon_registered_trace

-- Local disk comparison and the scope of the new endpoints
#check Polygon.disk_complete
#print Polygon.Transfer.NormalForm.Sectors.PhysicalDiskCover
#print Polygon.Transfer.NormalForm.Sectors.PhysicalDisks
#print Polygon.Transfer.NormalForm.Sectors.HexDiskCover
#print Polygon.Transfer.NormalForm.Sectors.Mobile.Matching
#print Polygon.Transfer.NormalForm.Sectors.Mobile.WindowData
#print Polygon.Transfer.NormalForm.Sectors.Mobile.Branches
#print Polygon.Transfer.NormalForm.Sectors.Seam.Assembly
#print Polygon.Transfer.NormalForm.Sectors.Mobile.OffAxis
#print Polygon.Transfer.NormalForm.Sectors.Drift.Patch
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.smooth_cycles
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.product_field
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.cyclic_expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.WindowData.strict
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.width_exists
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.sumField_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.Branches.trace
#print axioms Polygon.Transfer.NormalForm.Sectors.Seam.full_disk
#print axioms Polygon.Transfer.NormalForm.Sectors.Seam.split_mass
#print axioms Polygon.Transfer.NormalForm.Sectors.Seam.Disk.exact_sum
#print axioms Polygon.Transfer.NormalForm.Sectors.Seam.Assembly.estimate
#print axioms Polygon.Transfer.NormalForm.Sectors.FastPatch.one_power
#print axioms Polygon.Transfer.NormalForm.Sectors.FastPatch.uniform
#print axioms Polygon.Transfer.NormalForm.Sectors.FastPatch.Patch.rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Drift.identity
#print axioms Polygon.Transfer.NormalForm.Sectors.Drift.step_phase
#print axioms Polygon.Transfer.NormalForm.Sectors.Drift.Patch.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.OffAxis.rate
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Located.join
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.axis_derivative
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.moving_stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.stationary
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.center_exists
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Spaced.gram_det
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.signed_flux
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.coefficient_at
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Center.lead_mixed
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Center.hex_arm
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Center.selected_arm
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.AxisPartition.labelled
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.AxisPartition.wrap_integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.open_masks
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.value_sum_wrapped
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.Matching.compare
#print axioms Polygon.Transfer.NormalForm.Sectors.PhysicalSamples.closed_clock
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.closed_clock
#print axioms Polygon.Transfer.NormalForm.Sectors.PhysicalSamples.CoreSymbols.missing
#print axioms Polygon.Transfer.NormalForm.Sectors.HexSamples.CoreSymbols.missing
#print axioms Polygon.Transfer.NormalForm.Sectors.physical_core_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.hexagon_core_trace
#print axioms Polygon.Transfer.NormalForm.Sectors.PhysicalDisks.matching
#print axioms Polygon.Transfer.NormalForm.Sectors.HexDisks.matching
#print axioms Polygon.Transfer.NormalForm.Sectors.PhysicalDiskCover.core
#print axioms Polygon.Transfer.NormalForm.Sectors.HexDiskCover.core
#print axioms Polygon.core_complete
#print axioms Polygon.hexagon_core_complete
#print axioms Polygon.disk_complete
#print axioms Polygon.hexagon_disk_complete

-- Measured coefficients and the remaining support question.
#check Polygon.support_complete
#check Polygon.hexagon_support_complete
#print Polygon.Transfer.NormalForm.Sectors.Unfold.HexSupport
#print Polygon.Transfer.Shear.Core.Arms.SupportData
#check Polygon.hits_complete
#check Polygon.hexagon_hits_complete
#check Polygon.time_complete
#check Polygon.hexagon_time_complete
#check Polygon.mass_complete
#check Polygon.Transfer.NormalForm.Sectors.Unfold.general_measured
#check Polygon.Transfer.NormalForm.Sectors.Unfold.hexagon_measured
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.measured
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.general
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_general
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_hex
#check Polygon.Transfer.Shear.Mark.card
#check Polygon.Transfer.Shear.Mark.invariant
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.realWeights
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Complete.weights
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Complete.localWeights
#print Polygon.Transfer.NormalForm.Sectors.Unfold.vector
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.Hits
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.Cluster
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.Timed
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.Times
#print Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.Reads
#print Polygon.Transfer.NormalForm.Sectors.Unfold.HexHits
#print Polygon.Transfer.Shear.Core.Arms.HitData
#print Polygon.Transfer.Shear.Mark.Cyclic
#print Polygon.Transfer.Shear.Mark.multiplicity
#print axioms Polygon.hits_complete
#print axioms Polygon.hexagon_hits_complete
#print axioms Polygon.time_complete
#print axioms Polygon.hexagon_time_complete
#print axioms Polygon.mass_complete
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.general_measured
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.hexagon_measured
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.measured
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.general
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_general
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.tracked_hex
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.index_eq
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Clock.local_mass
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.balance
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.marked
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.expansion
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Mass.transfer
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.rapid
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_timed
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_timed
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.register
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.stitch
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Registry.integral
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.Certified.profile
#print axioms Polygon.Transfer.NormalForm.Sectors.Mobile.varying_rate
#print axioms Polygon.Transfer.NormalForm.Sectors.Stage.timeline
#print axioms Polygon.Transfer.Shear.Mark.card
#print axioms Polygon.Transfer.Shear.Mark.invariant
#print axioms Polygon.Transfer.Shear.Mark.multiplicity_pos
#print axioms Polygon.Transfer.Shear.Core.Arms.ScaledData.generation
#print axioms Polygon.support_complete
#print axioms Polygon.hexagon_support_complete

-- All orders, without a wave or geometric premise.
#check Polygon.hear_near_regular
#check Polygon.all_complete
#check Polygon.all_rigidity
#check Polygon.high_fixed
#check Polygon.hexagon_all_complete
#check Polygon.all_heat_range
#check Polygon.all_germs
#check Polygon.HeatJetSpan.all_degrees
#check Polygon.Transfer.NormalForm.Sectors.Unfold.hex_all_hits
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hits
#check Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.realizes
#check Polygon.Transfer.NormalForm.Sectors.Hit.incidence
#check Polygon.Transfer.NormalForm.Sectors.Hit.agree
#check Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.shift_iff
#check Polygon.Transfer.Shear.Core.Arms.all_hits
#check Polygon.Transfer.Shear.Core.Arms.all_markings
#print Polygon.dirichlet
#print Polygon.Regular
#print Polygon.vertex
#print Polygon.InverseConclusions
#print Polygon.AnalyticGeneration
#print Polygon.HeatJetSpan.raw
#print Polygon.Transfer.NormalForm.Sectors.Stage.Separates
#print Polygon.Transfer.NormalForm.Sectors.Hit.Rigid
#print axioms Polygon.hear_near_regular
#print axioms Polygon.all_complete
#print axioms Polygon.all_rigidity
#print axioms Polygon.high_fixed
#print axioms Polygon.hexagon_all_complete
#print axioms Polygon.all_heat_range
#print axioms Polygon.all_germs
#print axioms Polygon.HeatJetSpan.all_degrees
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.hex_all_hits
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.physical_hits
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_hits
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hits
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.realizes
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.reads_at
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.active_at
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.fine_general
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.fine_hex
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.models
#print axioms Polygon.Transfer.NormalForm.Sectors.Unfold.Scan.hex_models
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.incidence
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.agree
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.primitive
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.related
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.Rigid.move
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.slot_time
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.blocks
#print axioms Polygon.Transfer.NormalForm.Sectors.Stage.resolve_family
#print axioms Polygon.Transfer.NormalForm.Sectors.Stage.focus
#print axioms Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.shift_iff
#print axioms Polygon.Transfer.NormalForm.Sectors.FamilyCurve.Follows.at_arm
#print axioms Polygon.Transfer.NormalForm.Sectors.Mesh.Seed.hits_at
#print axioms Polygon.Transfer.NormalForm.Sectors.CornerPlan.Join.sample_fold
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.frequent_nonzero
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.rigid_general
#print axioms Polygon.Transfer.NormalForm.Sectors.Hit.rigid_hex
#print axioms Polygon.Transfer.Shear.Core.Arms.all_hits
#print axioms Polygon.Transfer.Shear.Core.Arms.all_markings
#print axioms Polygon.Transfer.Shear.Core.Arms.all_scaled_tests
#print axioms Polygon.Transfer.detects_all_degrees
#print axioms Polygon.dirichlet_eq
