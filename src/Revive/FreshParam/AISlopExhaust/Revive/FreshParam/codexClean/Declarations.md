# Rocq declaration index

The 115 source modules in `codexClean` contain 2,545 named declarations in the categories below. Names and locations were matched against Rocq’s compiled declaration metadata. This count includes section-local lemmas, mutual definitions, typeclass instances and explicitly named induction schemes. It excludes constructors, record fields, notations, tactics, section parameters and automatically generated declarations.

The main theorem is in [Main.v](Main.v). Its observer lemmas are in [ObserverModel.v](ObserverModel.v).

## [Boundary.v](Boundary.v)

- **Lemmas** — [context_inclusion](Boundary.v#L14).
- **Theorems** — [wrapped_reflects](Boundary.v#L22), [dictionary_equation_not_derivable](Boundary.v#L36), [dictionary_boundary](Boundary.v#L44), [dictionary_observer_has_no_PL_tests](Boundary.v#L62).

## [Inclusion.v](Inclusion.v)

- **Lemmas** — [embed_typed](Inclusion.v#L4).

## [Main.v](Main.v)

- **Theorems** — [model_wrapping](Main.v#L10), [wrapped](Main.v#L29), [literal](Main.v#L39).

## [ObservationTests.v](ObservationTests.v)

- **Definitions** — [adequate](ObservationTests.v#L9).
- **Lemmas** — [halt_is_boolean](ObservationTests.v#L14), [observations_determine_outcome](ObservationTests.v#L22), [outcome_observation](ObservationTests.v#L48).
- **Theorems** — [adequacy_implies_agreement](ObservationTests.v#L37).

## [ObserverModel.v](ObserverModel.v)

- **Definitions** — [client](ObserverModel.v#L29), [experiment](ObserverModel.v#L53), [observer](ObserverModel.v#L56).
- **Lemmas** — [client_typed](ObserverModel.v#L31), [client_observations](ObserverModel.v#L39), [fixed_test_congruence](ObserverModel.v#L74), [experiment_extensional](ObserverModel.v#L97).
- **Theorems** — [ground_characterization](ObserverModel.v#L14), [observer_adequacy](ObserverModel.v#L58), [native_model_adequacy](ObserverModel.v#L84), [observer_extensional](ObserverModel.v#L109).

## [Representation.v](Representation.v)

- **Definitions** — [fields_at](Representation.v#L14), [consumer](Representation.v#L15), [existential](Representation.v#L16), [package](Representation.v#L17), [invariant_for](Representation.v#L42).
- **Lemmas** — [package_typed](Representation.v#L22), [close_fields](Representation.v#L46), [closed_tlamC](Representation.v#L53), [closed_lam](Representation.v#L60), [close_body](Representation.v#L68), [packages_related](Representation.v#L79).
- **Theorems** — [representation_independence](Representation.v#L95).

## [Roadmap.v](Roadmap.v)

- **Definitions** — [wrapped_transfer](Roadmap.v#L6), [literal_conservativity](Roadmap.v#L12).

## [Abstraction/Conservativity/Allocation.v](Abstraction/Conservativity/Allocation.v)

- **Definitions** — [redex](Abstraction/Conservativity/Allocation.v#L11), [result](Abstraction/Conservativity/Allocation.v#L12), [published](Abstraction/Conservativity/Allocation.v#L13), [empty_certificate](Abstraction/Conservativity/Allocation.v#L29).
- **Lemmas** — [source_types](Abstraction/Conservativity/Allocation.v#L15), [type_beta](Abstraction/Conservativity/Allocation.v#L23), [empty_separates](Abstraction/Conservativity/Allocation.v#L32).
- **Theorems** — [fixed_script_shortcut_fails](Abstraction/Conservativity/Allocation.v#L41).

## [Abstraction/Conservativity/Example.v](Abstraction/Conservativity/Example.v)

- **Definitions** — [bits](Abstraction/Conservativity/Example.v#L14), [bit_read](Abstraction/Conservativity/Example.v#L15), [pair_read](Abstraction/Conservativity/Example.v#L16), [data1](Abstraction/Conservativity/Example.v#L17), [data2](Abstraction/Conservativity/Example.v#L18), [left_package](Abstraction/Conservativity/Example.v#L19), [right_package](Abstraction/Conservativity/Example.v#L20), [paired](Abstraction/Conservativity/Example.v#L21), [testC](Abstraction/Conservativity/Example.v#L22), [ctx](Abstraction/Conservativity/Example.v#L23).
- **Lemmas** — [reads_related](Abstraction/Conservativity/Example.v#L40), [source_eq](Abstraction/Conservativity/Example.v#L57).
- **Theorems** — [contextual_eq](Abstraction/Conservativity/Example.v#L104).

## [Abstraction/Conservativity/Link.v](Abstraction/Conservativity/Link.v)

- **Definitions** — [certificate](Abstraction/Conservativity/Link.v#L9), [run_test](Abstraction/Conservativity/Link.v#L11), [observes_commands](Abstraction/Conservativity/Link.v#L14), [test](Abstraction/Conservativity/Link.v#L16).

## [Abstraction/Conservativity/SealTest.v](Abstraction/Conservativity/SealTest.v)

- **Definitions** — [boolean](Abstraction/Conservativity/SealTest.v#L10), [answer](Abstraction/Conservativity/SealTest.v#L11), [opening](Abstraction/Conservativity/SealTest.v#L12), [program_at](Abstraction/Conservativity/SealTest.v#L14), [alloc](Abstraction/Conservativity/SealTest.v#L15), [inspect](Abstraction/Conservativity/SealTest.v#L16), [first](Abstraction/Conservativity/SealTest.v#L17), [second](Abstraction/Conservativity/SealTest.v#L18), [instructions](Abstraction/Conservativity/SealTest.v#L19).
- **Lemmas** — [valid](Abstraction/Conservativity/SealTest.v#L20), [typed](Abstraction/Conservativity/SealTest.v#L26), [after_allocation](Abstraction/Conservativity/SealTest.v#L32), [play_for](Abstraction/Conservativity/SealTest.v#L35), [both_answers](Abstraction/Conservativity/SealTest.v#L49).

## [Abstraction/Conservativity/TwinCommands.v](Abstraction/Conservativity/TwinCommands.v)

- **Definitions** — [wire](Abstraction/Conservativity/TwinCommands.v#L16), [generating](Abstraction/Conservativity/TwinCommands.v#L17), [sending](Abstraction/Conservativity/TwinCommands.v#L18), [receiving](Abstraction/Conservativity/TwinCommands.v#L19), [to_sender](Abstraction/Conservativity/TwinCommands.v#L20), [to_receiver](Abstraction/Conservativity/TwinCommands.v#L21), [bits](Abstraction/Conservativity/TwinCommands.v#L22), [encode](Abstraction/Conservativity/TwinCommands.v#L30), [d_internal](Abstraction/Conservativity/TwinCommands.v#L32), [d_create](Abstraction/Conservativity/TwinCommands.v#L33), [d_miss](Abstraction/Conservativity/TwinCommands.v#L34), [d_pull](Abstraction/Conservativity/TwinCommands.v#L35), [d_push](Abstraction/Conservativity/TwinCommands.v#L36), [d_take](Abstraction/Conservativity/TwinCommands.v#L37), [d_deliver](Abstraction/Conservativity/TwinCommands.v#L38), [birth_point](Abstraction/Conservativity/TwinCommands.v#L44), [test_point](Abstraction/Conservativity/TwinCommands.v#L45), [stamp](Abstraction/Conservativity/TwinCommands.v#L46), [public](Abstraction/Conservativity/TwinCommands.v#L48), [project](Abstraction/Conservativity/TwinCommands.v#L50), [initial](Abstraction/Conservativity/TwinCommands.v#L51), [next](Abstraction/Conservativity/TwinCommands.v#L52), [fresh_point](Abstraction/Conservativity/TwinCommands.v#L53), [register](Abstraction/Conservativity/TwinCommands.v#L54), [signal](Abstraction/Conservativity/TwinCommands.v#L72), [certified](Abstraction/Conservativity/TwinCommands.v#L77), [issue_optional](Abstraction/Conservativity/TwinCommands.v#L78).
- **Inductive types and relations** — [marker](Abstraction/Conservativity/TwinCommands.v#L41), [protocol](Abstraction/Conservativity/TwinCommands.v#L57), [script_from](Abstraction/Conservativity/TwinCommands.v#L74), [plays](Abstraction/Conservativity/TwinCommands.v#L79).
- **Records** — [point](Abstraction/Conservativity/TwinCommands.v#L40), [memo](Abstraction/Conservativity/TwinCommands.v#L42), [control](Abstraction/Conservativity/TwinCommands.v#L43).
- **Lemmas** — [public_length](Abstraction/Conservativity/TwinCommands.v#L84), [public_lookup](Abstraction/Conservativity/TwinCommands.v#L86), [public_keys](Abstraction/Conservativity/TwinCommands.v#L93), [project_state](Abstraction/Conservativity/TwinCommands.v#L95), [project_new](Abstraction/Conservativity/TwinCommands.v#L97), [key_invariant](Abstraction/Conservativity/TwinCommands.v#L104), [project_permitted](Abstraction/Conservativity/TwinCommands.v#L111), [identify](Abstraction/Conservativity/TwinCommands.v#L126), [public_authorization](Abstraction/Conservativity/TwinCommands.v#L133), [emit](Abstraction/Conservativity/TwinCommands.v#L160), [consume](Abstraction/Conservativity/TwinCommands.v#L167), [start_then](Abstraction/Conservativity/TwinCommands.v#L175), [concatenate](Abstraction/Conservativity/TwinCommands.v#L188), [describe](Abstraction/Conservativity/TwinCommands.v#L190), [initial_erase](Abstraction/Conservativity/TwinCommands.v#L224), [erased_typing](Abstraction/Conservativity/TwinCommands.v#L227).
- **Theorems** — [accepts_only_schedules](Abstraction/Conservativity/TwinCommands.v#L177), [schedule_has_script](Abstraction/Conservativity/TwinCommands.v#L204), [native_iff_public_dialogue](Abstraction/Conservativity/TwinCommands.v#L242).
- **Corollaries** — [accepted_start](Abstraction/Conservativity/TwinCommands.v#L210), [reflected_dialogue](Abstraction/Conservativity/TwinCommands.v#L215), [native_dialogue](Abstraction/Conservativity/TwinCommands.v#L235).

## [Abstraction/Conservativity/Values.v](Abstraction/Conservativity/Values.v)

- **Lemmas** — [return_hole](Abstraction/Conservativity/Values.v#L10), [congruent_returns](Abstraction/Conservativity/Values.v#L14), [return_type](Abstraction/Conservativity/Values.v#L22).
- **Theorems** — [literal](Abstraction/Conservativity/Values.v#L25), [wrapped](Abstraction/Conservativity/Values.v#L34).

## [Abstraction/Object.v](Abstraction/Object.v)

- **Definitions** — [state](Abstraction/Object.v#L15), [observer](Abstraction/Object.v#L16), [fields](Abstraction/Object.v#L17), [object](Abstraction/Object.v#L18), [send](Abstraction/Object.v#L19), [inspect](Abstraction/Object.v#L20), [examine](Abstraction/Object.v#L21).
- **Lemmas** — [examine_typed](Abstraction/Object.v#L23), [open_package](Abstraction/Object.v#L31), [expose_object](Abstraction/Object.v#L49), [after_object](Abstraction/Object.v#L57), [body_typed](Abstraction/Object.v#L64), [fields_related](Abstraction/Object.v#L69).
- **Theorems** — [object_transfer](Abstraction/Object.v#L91).

## [Abstraction/Observation.v](Abstraction/Observation.v)

- **Lemmas** — [ground_witness_change](Abstraction/Observation.v#L15), [observation_suffix](Abstraction/Observation.v#L30), [runs_agree](Abstraction/Observation.v#L36), [compare_after](Abstraction/Observation.v#L41), [ground_related](Abstraction/Observation.v#L50).

## [Bridge/AdapterSubstitution.v](Bridge/AdapterSubstitution.v)

- **Definitions** — [intro_env](Bridge/AdapterSubstitution.v#L16).
- **Lemmas** — [fixes_under](Bridge/AdapterSubstitution.v#L10), [fixed_view](Bridge/AdapterSubstitution.v#L12), [closes_one](Bridge/AdapterSubstitution.v#L14), [closes_intro](Bridge/AdapterSubstitution.v#L17), [fixes_intro](Bridge/AdapterSubstitution.v#L19), [closes_elim](Bridge/AdapterSubstitution.v#L25), [closes_atC](Bridge/AdapterSubstitution.v#L30), [closes_arg](Bridge/AdapterSubstitution.v#L34), [closes_pair](Bridge/AdapterSubstitution.v#L38).
- **Theorems** — [adapter_sub](Bridge/AdapterSubstitution.v#L47).

## [Bridge/Adapters.v](Bridge/Adapters.v)

- **Definitions** — [viewV](Bridge/Adapters.v#L9), [viewC](Bridge/Adapters.v#L10), [introV](Bridge/Adapters.v#L11), [elimV](Bridge/Adapters.v#L12), [inner_env](Bridge/Adapters.v#L47).
- **Recursive definitions** — [adaptV](Bridge/Adapters.v#L18), [adaptC](Bridge/Adapters.v#L25).
- **Lemmas** — [old_wrapper](Bridge/Adapters.v#L33), [viewV_pair](Bridge/Adapters.v#L38), [viewV_thunk](Bridge/Adapters.v#L40), [viewC_arr](Bridge/Adapters.v#L42), [viewC_allC](Bridge/Adapters.v#L44), [intro_typed](Bridge/Adapters.v#L48), [elim_typed](Bridge/Adapters.v#L51), [adapters_typed](Bridge/Adapters.v#L70).

## [Bridge/Boundary.v](Bridge/Boundary.v)

- **Definitions** — [rv](Bridge/Boundary.v#L13), [rc](Bridge/Boundary.v#L15).
- **Lemmas** — [rc_expand](Bridge/Boundary.v#L22), [rc_app](Bridge/Boundary.v#L29), [rc_lam](Bridge/Boundary.v#L37), [rc_fresh](Bridge/Boundary.v#L49), [tsubstV_lam](Bridge/Boundary.v#L58), [rc_tlamV](Bridge/Boundary.v#L65), [rc_tappC](Bridge/Boundary.v#L83), [rc_tlamC](Bridge/Boundary.v#L92), [rv_force](Bridge/Boundary.v#L104), [rv_thunk](Bridge/Boundary.v#L114).
- **Instances** — [rv_persist](Bridge/Boundary.v#L17), [rc_persist](Bridge/Boundary.v#L19).

## [Bridge/Characterization.v](Bridge/Characterization.v)

- **Definitions** — [signature](Bridge/Characterization.v#L10).
- **Lemmas** — [native_face](Bridge/Characterization.v#L13), [sides](Bridge/Characterization.v#L15), [context_realizes_left](Bridge/Characterization.v#L17), [context_realizes_right](Bridge/Characterization.v#L29), [context_realizes_adapter](Bridge/Characterization.v#L42).
- **Theorems** — [closed_characterization](Bridge/Characterization.v#L52).

## [Bridge/CloseApply.v](Bridge/CloseApply.v)

- **Definitions** — [atV](Bridge/CloseApply.v#L15), [atC](Bridge/CloseApply.v#L16), [atArg](Bridge/CloseApply.v#L17), [package](Bridge/CloseApply.v#L21), [package_type](Bridge/CloseApply.v#L22), [reopen](Bridge/CloseApply.v#L23).
- **Recursive definitions** — [closeV](Bridge/CloseApply.v#L11), [closeC](Bridge/CloseApply.v#L12), [allV](Bridge/CloseApply.v#L13), [allC](Bridge/CloseApply.v#L14), [openV](Bridge/CloseApply.v#L18), [openC](Bridge/CloseApply.v#L19), [apply_args](Bridge/CloseApply.v#L20).
- **Lemmas** — [pure_subst](Bridge/CloseApply.v#L25), [pure_ren](Bridge/CloseApply.v#L32), [atV_steps](Bridge/CloseApply.v#L34), [atC_steps](Bridge/CloseApply.v#L36), [atArg_steps](Bridge/CloseApply.v#L38), [openV_steps](Bridge/CloseApply.v#L40), [openC_steps](Bridge/CloseApply.v#L42), [args_steps](Bridge/CloseApply.v#L44), [betaV](Bridge/CloseApply.v#L47), [betaC](Bridge/CloseApply.v#L50), [betaArg](Bridge/CloseApply.v#L53), [openedV](Bridge/CloseApply.v#L56), [openedC](Bridge/CloseApply.v#L58), [opened_term](Bridge/CloseApply.v#L60).
- **Theorems** — [reopened](Bridge/CloseApply.v#L65).

## [Bridge/ContextPath.v](Bridge/ContextPath.v)

- **Definitions** — [lift_slot](Bridge/ContextPath.v#L21), [under_type](Bridge/ContextPath.v#L27), [slot_scope](Bridge/ContextPath.v#L30), [fixes_types](Bridge/ContextPath.v#L47), [neutral](Bridge/ContextPath.v#L48).
- **Recursive definitions** — [cpath](Bridge/ContextPath.v#L9), [vpath](Bridge/ContextPath.v#L17), [lift_path](Bridge/ContextPath.v#L26), [frame_type](Bridge/ContextPath.v#L29), [boundedV](Bridge/ContextPath.v#L59), [boundedC](Bridge/ContextPath.v#L62).
- **Inductive types and relations** — [binder](Bridge/ContextPath.v#L8).
- **Lemmas** — [framed](Bridge/ContextPath.v#L32), [neutral_lift](Bridge/ContextPath.v#L49), [fixed_vty](Bridge/ContextPath.v#L55), [fixed_cty](Bridge/ContextPath.v#L57), [bounded_typing](Bridge/ContextPath.v#L69), [fixed_term](Bridge/ContextPath.v#L79), [typed_neutral](Bridge/ContextPath.v#L97), [plugging](Bridge/ContextPath.v#L106).

## [Bridge/Extensional.v](Bridge/Extensional.v)

- **Definitions** — [Jc](Bridge/Extensional.v#L34).
- **Recursive definitions** — [Jv](Bridge/Extensional.v#L15), [Jtest](Bridge/Extensional.v#L22).
- **Lemmas** — [J_persistent](Bridge/Extensional.v#L37), [J_expand](Bridge/Extensional.v#L45), [J_new](Bridge/Extensional.v#L53), [J_arr](Bridge/Extensional.v#L61), [J_allV](Bridge/Extensional.v#L74), [J_allC](Bridge/Extensional.v#L88).
- **Instances** — [Jv_persist](Bridge/Extensional.v#L40), [Jtest_persist](Bridge/Extensional.v#L41), [Jc_persist](Bridge/Extensional.v#L42).

## [Bridge/FreeSlots.v](Bridge/FreeSlots.v)

- **Definitions** — [framed_sub](Bridge/FreeSlots.v#L9), [install](Bridge/FreeSlots.v#L11).
- **Lemmas** — [install_framed](Bridge/FreeSlots.v#L12), [framed_under](Bridge/FreeSlots.v#L17), [path_framed](Bridge/FreeSlots.v#L30), [commutes_swap](Bridge/FreeSlots.v#L38), [variable_sub](Bridge/FreeSlots.v#L54), [variables_sub](Bridge/FreeSlots.v#L62), [crossed_sub](Bridge/FreeSlots.v#L68).

## [Bridge/Fresh.v](Bridge/Fresh.v)

- **Definitions** — [fresh_app](Bridge/Fresh.v#L72).
- **Lemmas** — [E_new_rel](Bridge/Fresh.v#L12), [E_app_rel](Bridge/Fresh.v#L49), [E_tappV_rel](Bridge/Fresh.v#L59), [subst_fresh_app](Bridge/Fresh.v#L75), [fresh_step](Bridge/Fresh.v#L84), [E_fresh_app](Bridge/Fresh.v#L89).

## [Bridge/Hoist.v](Bridge/Hoist.v)

- **Definitions** — [stable](Bridge/Hoist.v#L9), [vars_upto](Bridge/Hoist.v#L61).
- **Recursive definitions** — [abstract](Bridge/Hoist.v#L40), [abstract_type](Bridge/Hoist.v#L42), [curry_context](Bridge/Hoist.v#L45).
- **Lemmas** — [frame_value](Bridge/Hoist.v#L10), [frame_comp](Bridge/Hoist.v#L16), [frame_shiftV](Bridge/Hoist.v#L21), [frame_shiftC](Bridge/Hoist.v#L23), [frame_context](Bridge/Hoist.v#L27), [curry_context_typed](Bridge/Hoist.v#L47), [curry_plug](Bridge/Hoist.v#L55).

## [Bridge/Literal.v](Bridge/Literal.v)

- **Definitions** — [boundary_context](Bridge/Literal.v#L12).
- **Lemmas** — [boundary_typed](Bridge/Literal.v#L14), [boundary_step](Bridge/Literal.v#L20), [empty_environment](Bridge/Literal.v#L27), [expose_left](Bridge/Literal.v#L29), [expose_right](Bridge/Literal.v#L40).
- **Theorems** — [wrapped_is_boundary](Bridge/Literal.v#L53), [literal_suffices](Bridge/Literal.v#L63).

## [Bridge/Mixed.v](Bridge/Mixed.v)

- **Definitions** — [protected_abs](Bridge/Mixed.v#L13).
- **Lemmas** — [step_plain_abs](Bridge/Mixed.v#L14), [step_protected_abs](Bridge/Mixed.v#L16), [left_abs](Bridge/Mixed.v#L25), [right_abs](Bridge/Mixed.v#L32), [left_inst](Bridge/Mixed.v#L39), [right_inst](Bridge/Mixed.v#L47).
- **Theorems** — [raw_translated](Bridge/Mixed.v#L56).

## [Bridge/MixedBoundary.v](Bridge/MixedBoundary.v)

- **Definitions** — [mode](Bridge/MixedBoundary.v#L12), [published](Bridge/MixedBoundary.v#L15), [left_case](Bridge/MixedBoundary.v#L16), [right_case](Bridge/MixedBoundary.v#L17), [enter](Bridge/MixedBoundary.v#L18), [request](Bridge/MixedBoundary.v#L20), [callV](Bridge/MixedBoundary.v#L21), [bv](Bridge/MixedBoundary.v#L43), [bc](Bridge/MixedBoundary.v#L44).
- **Inductive types and relations** — [face](Bridge/MixedBoundary.v#L11).
- **Lemmas** — [introduced](Bridge/MixedBoundary.v#L22), [eliminated](Bridge/MixedBoundary.v#L29), [bc_expand](Bridge/MixedBoundary.v#L49), [bv_force](Bridge/MixedBoundary.v#L52), [bv_thunk](Bridge/MixedBoundary.v#L57), [bv_pair](Bridge/MixedBoundary.v#L59), [bc_app](Bridge/MixedBoundary.v#L62), [bc_lam](Bridge/MixedBoundary.v#L65), [bc_absC](Bridge/MixedBoundary.v#L72), [bc_instC](Bridge/MixedBoundary.v#L79), [bc_absV](Bridge/MixedBoundary.v#L82), [bc_instV](Bridge/MixedBoundary.v#L102).
- **Instances** — [bv_persist](Bridge/MixedBoundary.v#L45), [bc_persist](Bridge/MixedBoundary.v#L47).

## [Bridge/MixedConversion.v](Bridge/MixedConversion.v)

- **Definitions** — [convertV](Bridge/MixedConversion.v#L14), [value_law](Bridge/MixedConversion.v#L18), [comp_law](Bridge/MixedConversion.v#L19).
- **Lemmas** — [atomic_value](Bridge/MixedConversion.v#L24), [atomic_comp](Bridge/MixedConversion.v#L31), [thunk_law](Bridge/MixedConversion.v#L35), [pair_law](Bridge/MixedConversion.v#L44), [arrow_law](Bridge/MixedConversion.v#L65), [universal_law](Bridge/MixedConversion.v#L75), [comppoly_law](Bridge/MixedConversion.v#L81).
- **Theorems** — [adapter_conversion](Bridge/MixedConversion.v#L88).

## [Bridge/Observation.v](Bridge/Observation.v)

- **Definitions** — [same_observation](Bridge/Observation.v#L12), [witnesses](Bridge/Observation.v#L14), [OE](Bridge/Observation.v#L22).
- **Lemmas** — [witnesses_prefix](Bridge/Observation.v#L16), [OE_term](Bridge/Observation.v#L25), [OE_err](Bridge/Observation.v#L30), [OE_expand_step](Bridge/Observation.v#L32), [OE_steps_r](Bridge/Observation.v#L43), [OE_expand](Bridge/Observation.v#L50), [OE_new_right](Bridge/Observation.v#L58), [OE_new_left](Bridge/Observation.v#L66), [OE_new_spine](Bridge/Observation.v#L84).
- **Theorems** — [OE_outcome](Bridge/Observation.v#L123).

## [Bridge/OpenAdapters.v](Bridge/OpenAdapters.v)

- **Definitions** — [adapt_var](Bridge/OpenAdapters.v#L12), [boundary_program](Bridge/OpenAdapters.v#L16), [bindings](Bridge/OpenAdapters.v#L65).
- **Recursive definitions** — [adapt_vars](Bridge/OpenAdapters.v#L14).
- **Lemmas** — [public_vars](Bridge/OpenAdapters.v#L18), [public_program](Bridge/OpenAdapters.v#L23), [lookup_spot](Bridge/OpenAdapters.v#L26), [lookup_replaced](Bridge/OpenAdapters.v#L28), [adapted_variables_typed](Bridge/OpenAdapters.v#L35), [boundary_program_typed](Bridge/OpenAdapters.v#L53), [converted_bindings](Bridge/OpenAdapters.v#L67), [open_conversion](Bridge/OpenAdapters.v#L97), [raw_boundary_typed](Bridge/OpenAdapters.v#L112).
- **Theorems** — [wrapped_is_open_boundary](Bridge/OpenAdapters.v#L121), [native_relation_suffices](Bridge/OpenAdapters.v#L132).

## [Bridge/OpenCharacterization.v](Bridge/OpenCharacterization.v)

- **Definitions** — [test_body](Bridge/OpenCharacterization.v#L40), [hoisted](Bridge/OpenCharacterization.v#L42).
- **Lemmas** — [native_endpoint](Bridge/OpenCharacterization.v#L18), [cross_open_rule](Bridge/OpenCharacterization.v#L30), [open_typed_root](Bridge/OpenCharacterization.v#L46), [hoisted_typed](Bridge/OpenCharacterization.v#L56), [pure_outcome](Bridge/OpenCharacterization.v#L72), [outcome_trans](Bridge/OpenCharacterization.v#L82), [outcome_sym](Bridge/OpenCharacterization.v#L84), [hoisted_beta](Bridge/OpenCharacterization.v#L87), [reopened_client](Bridge/OpenCharacterization.v#L103).
- **Theorems** — [cross_congruence](Bridge/OpenCharacterization.v#L121), [wrapped_iff_literal](Bridge/OpenCharacterization.v#L131), [roadmap_iff_conservativity](Bridge/OpenCharacterization.v#L145).

## [Bridge/PathAbstraction.v](Bridge/PathAbstraction.v)

- **Definitions** — [close_hole](Bridge/PathAbstraction.v#L21), [closure_kind](Bridge/PathAbstraction.v#L22), [close_term](Bridge/PathAbstraction.v#L23), [open_term](Bridge/PathAbstraction.v#L24), [equivalent](Bridge/PathAbstraction.v#L82).
- **Recursive definitions** — [type_close](Bridge/PathAbstraction.v#L9), [quantify](Bridge/PathAbstraction.v#L12), [type_open](Bridge/PathAbstraction.v#L15), [type_context](Bridge/PathAbstraction.v#L18), [term_depth](Bridge/PathAbstraction.v#L76), [terms_under](Bridge/PathAbstraction.v#L100), [types_under](Bridge/PathAbstraction.v#L101).
- **Lemmas** — [type_close_typed](Bridge/PathAbstraction.v#L25), [type_context_plug](Bridge/PathAbstraction.v#L27), [close_hole_typed](Bridge/PathAbstraction.v#L29), [close_hole_plug](Bridge/PathAbstraction.v#L34), [type_open_pure](Bridge/PathAbstraction.v#L36), [type_inverse](Bridge/PathAbstraction.v#L38), [opened_closure](Bridge/PathAbstraction.v#L44), [apply_args_typed](Bridge/PathAbstraction.v#L49), [open_typevar_v](Bridge/PathAbstraction.v#L55), [open_typevar_c](Bridge/PathAbstraction.v#L60), [open_types_typed](Bridge/PathAbstraction.v#L65), [external_application_typed](Bridge/PathAbstraction.v#L72), [context_depth](Bridge/PathAbstraction.v#L77), [equivalent_refl](Bridge/PathAbstraction.v#L83), [equivalent_trans](Bridge/PathAbstraction.v#L85), [equivalent_comp](Bridge/PathAbstraction.v#L87), [equivalent_lift](Bridge/PathAbstraction.v#L90), [type_term_commute](Bridge/PathAbstraction.v#L94), [terms_respect](Bridge/PathAbstraction.v#L103), [types_respect](Bridge/PathAbstraction.v#L105), [types_term](Bridge/PathAbstraction.v#L107), [terms_succ](Bridge/PathAbstraction.v#L112), [order_lifts](Bridge/PathAbstraction.v#L114), [atArg_sub](Bridge/PathAbstraction.v#L120), [atV_sub](Bridge/PathAbstraction.v#L125), [atC_sub](Bridge/PathAbstraction.v#L130), [args_sub](Bridge/PathAbstraction.v#L135), [reopen_types_sub](Bridge/PathAbstraction.v#L139), [open_term_sub](Bridge/PathAbstraction.v#L144).

## [Bridge/PlainEta.v](Bridge/PlainEta.v)

- **Definitions** — [oneV](Bridge/PlainEta.v#L13), [oneC](Bridge/PlainEta.v#L15), [eta_value](Bridge/PlainEta.v#L60), [eta_comp](Bridge/PlainEta.v#L62).
- **Lemmas** — [one_expand](Bridge/PlainEta.v#L21), [one_prod](Bridge/PlainEta.v#L23), [one_thunk](Bridge/PlainEta.v#L32), [one_arr](Bridge/PlainEta.v#L41), [one_allV](Bridge/PlainEta.v#L47), [one_allC](Bridge/PlainEta.v#L53), [atomicV](Bridge/PlainEta.v#L63), [atomicC](Bridge/PlainEta.v#L65), [eta_product](Bridge/PlainEta.v#L67), [eta_thunk](Bridge/PlainEta.v#L81), [eta_arrow](Bridge/PlainEta.v#L89), [eta_univ](Bridge/PlainEta.v#L99), [eta_compuniv](Bridge/PlainEta.v#L105).
- **Theorems** — [ordinary_eta](Bridge/PlainEta.v#L112).
- **Instances** — [oneV_persistent](Bridge/PlainEta.v#L17), [oneC_persistent](Bridge/PlainEta.v#L19).

## [Bridge/Reentry.v](Bridge/Reentry.v)

- **Definitions** — [cross_program](Bridge/Reentry.v#L13), [plain_eta](Bridge/Reentry.v#L14), [reenter](Bridge/Reentry.v#L15), [endpoint](Bridge/Reentry.v#L42), [one_env](Bridge/Reentry.v#L63).
- **Lemmas** — [cross_typed](Bridge/Reentry.v#L16), [plain_map](Bridge/Reentry.v#L25), [eta_typed](Bridge/Reentry.v#L27), [reenter_typed](Bridge/Reentry.v#L33), [ordinary_endpoint](Bridge/Reentry.v#L44), [cross_related](Bridge/Reentry.v#L49), [eta_env](Bridge/Reentry.v#L65), [eta_open](Bridge/Reentry.v#L88), [reentry_left](Bridge/Reentry.v#L101), [reentry_right](Bridge/Reentry.v#L110), [plain_eta_contextual](Bridge/Reentry.v#L121).
- **Theorems** — [ordinary_reentry](Bridge/Reentry.v#L128).

## [Bridge/Stacks.v](Bridge/Stacks.v)

- **Definitions** — [spine](Bridge/Stacks.v#L11).
- **Recursive definitions** — [run](Bridge/Stacks.v#L12).
- **Inductive types and relations** — [pure_steps](Bridge/Stacks.v#L22).
- **Lemmas** — [run_step](Bridge/Stacks.v#L18), [run_pure](Bridge/Stacks.v#L26), [pure_steps_state](Bridge/Stacks.v#L28), [E_expand_step](Bridge/Stacks.v#L33), [E_expand](Bridge/Stacks.v#L44), [run_new_nonterminal](Bridge/Stacks.v#L52), [E_new_spine](Bridge/Stacks.v#L59).

## [Bridge/TTBoundary.v](Bridge/TTBoundary.v)

- **Definitions** — [rv](Bridge/TTBoundary.v#L19), [rc](Bridge/TTBoundary.v#L20).
- **Lemmas** — [pure_beta](Bridge/TTBoundary.v#L11), [pure_tbeta](Bridge/TTBoundary.v#L13), [pure_force](Bridge/TTBoundary.v#L15), [rc_expand](Bridge/TTBoundary.v#L26), [rc_app](Bridge/TTBoundary.v#L30), [rc_lam](Bridge/TTBoundary.v#L33), [rc_fresh](Bridge/TTBoundary.v#L42), [rc_tlamV](Bridge/TTBoundary.v#L54), [rc_tappC](Bridge/TTBoundary.v#L68), [rc_tlamC](Bridge/TTBoundary.v#L71), [rv_force](Bridge/TTBoundary.v#L78), [rv_thunk](Bridge/TTBoundary.v#L83).
- **Instances** — [rv_persist](Bridge/TTBoundary.v#L21), [rc_persist](Bridge/TTBoundary.v#L23).

## [Bridge/TTCompat.v](Bridge/TTCompat.v)

- **Definitions** — [present_G](Bridge/TTCompat.v#L13), [present_qV](Bridge/TTCompat.v#L15), [present_qC](Bridge/TTCompat.v#L17), [G](Bridge/TTCompat.v#L284), [qV](Bridge/TTCompat.v#L286), [qC](Bridge/TTCompat.v#L288).
- **Lemmas** — [present_G_cons](Bridge/TTCompat.v#L22), [present_G_shiftV](Bridge/TTCompat.v#L27), [present_G_shiftC](Bridge/TTCompat.v#L34), [present_q_var](Bridge/TTCompat.v#L42), [present_q_true](Bridge/TTCompat.v#L45), [present_q_false](Bridge/TTCompat.v#L47), [present_q_pair](Bridge/TTCompat.v#L49), [present_q_thunk](Bridge/TTCompat.v#L55), [present_q_force](Bridge/TTCompat.v#L58), [present_q_lam](Bridge/TTCompat.v#L66), [present_q_app](Bridge/TTCompat.v#L74), [present_q_tlamC](Bridge/TTCompat.v#L81), [present_q_tappC](Bridge/TTCompat.v#L87), [present_q_tlamV](Bridge/TTCompat.v#L95), [present_q_tappV](Bridge/TTCompat.v#L101), [present_q_recB](Bridge/TTCompat.v#L109), [comp_recprod](Bridge/TTCompat.v#L119), [present_q_recPair](Bridge/TTCompat.v#L123), [present_q_halt](Bridge/TTCompat.v#L132), [run_err](Bridge/TTCompat.v#L139), [present_q_err](Bridge/TTCompat.v#L144), [present_q_fix](Bridge/TTCompat.v#L150), [present_q_inj](Bridge/TTCompat.v#L161), [present_q_new](Bridge/TTCompat.v#L171), [present_q_recOSum](Bridge/TTCompat.v#L179), [present_q_tr_tlamV](Bridge/TTCompat.v#L205), [present_q_tr_tappV](Bridge/TTCompat.v#L219), [G_cons](Bridge/TTCompat.v#L290), [G_shiftV](Bridge/TTCompat.v#L293), [G_shiftC](Bridge/TTCompat.v#L296), [q_var](Bridge/TTCompat.v#L299), [q_true](Bridge/TTCompat.v#L302), [q_false](Bridge/TTCompat.v#L304), [q_pair](Bridge/TTCompat.v#L306), [q_thunk](Bridge/TTCompat.v#L309), [q_force](Bridge/TTCompat.v#L312), [q_lam](Bridge/TTCompat.v#L315), [q_app](Bridge/TTCompat.v#L318), [q_tlamC](Bridge/TTCompat.v#L321), [q_tappC](Bridge/TTCompat.v#L323), [q_recB](Bridge/TTCompat.v#L326), [q_recPair](Bridge/TTCompat.v#L330), [q_halt](Bridge/TTCompat.v#L333), [q_err](Bridge/TTCompat.v#L335), [q_fix](Bridge/TTCompat.v#L337), [q_tlamV](Bridge/TTCompat.v#L342), [q_tappV](Bridge/TTCompat.v#L344), [q_inj](Bridge/TTCompat.v#L347), [q_new](Bridge/TTCompat.v#L350), [q_recOSum](Bridge/TTCompat.v#L353), [q_tr_tlamV](Bridge/TTCompat.v#L357), [q_tr_tappV](Bridge/TTCompat.v#L362).
- **Theorems** — [present_raw_fundamental](Bridge/TTCompat.v#L230), [present_translated_fundamental](Bridge/TTCompat.v#L258), [raw_fundamental](Bridge/TTCompat.v#L365), [translated_fundamental](Bridge/TTCompat.v#L369).
- **Instances** — [present_G_persist](Bridge/TTCompat.v#L19), [G_persist](Bridge/TTCompat.v#L340).

## [Bridge/TTModel.v](Bridge/TTModel.v)

- **Definitions** — [KR](Bridge/TTModel.v#L18), [kconsV](Bridge/TTModel.v#L20), [kconsC](Bridge/TTModel.v#L21), [TT](Bridge/TTModel.v#L22), [prefixV](Bridge/TTModel.v#L27), [test_prefix](Bridge/TTModel.v#L34), [presentC](Bridge/TTModel.v#L65), [tV](Bridge/TTModel.v#L172), [tK](Bridge/TTModel.v#L173), [tC](Bridge/TTModel.v#L174), [tVK_persistent](Bridge/TTModel.v#L175).
- **Recursive definitions** — [presentV](Bridge/TTModel.v#L43), [presentK](Bridge/TTModel.v#L53).
- **Inductive types and relations** — [presentation](Bridge/TTModel.v#L14).
- **Records** — [kenv](Bridge/TTModel.v#L19).
- **Lemmas** — [present_persistent](Bridge/TTModel.v#L66), [TT_proper](Bridge/TTModel.v#L74), [TT_expand](Bridge/TTModel.v#L79), [TT_new](Bridge/TTModel.v#L85), [TT_new_left](Bridge/TTModel.v#L93), [TT_new_right](Bridge/TTModel.v#L98), [present_arr](Bridge/TTModel.v#L104), [present_allC](Bridge/TTModel.v#L115), [present_tC_allV_raw](Bridge/TTModel.v#L127), [present_tC_allV_fresh](Bridge/TTModel.v#L138), [tC_plain_left](Bridge/TTModel.v#L149), [tC_plain_right](Bridge/TTModel.v#L160), [tC_arr](Bridge/TTModel.v#L179), [tC_allC](Bridge/TTModel.v#L183), [tC_allV_raw](Bridge/TTModel.v#L187), [tC_allV_fresh](Bridge/TTModel.v#L191).
- **Instances** — [prefixV_persist](Bridge/TTModel.v#L31), [test_prefix_persist](Bridge/TTModel.v#L40), [presentV_persist](Bridge/TTModel.v#L69), [presentK_persist](Bridge/TTModel.v#L70), [presentC_persist](Bridge/TTModel.v#L71), [tV_persist](Bridge/TTModel.v#L176), [tK_persist](Bridge/TTModel.v#L177), [tC_persist](Bridge/TTModel.v#L178).

## [Bridge/TTOpen.v](Bridge/TTOpen.v)

- **Definitions** — [setval](Bridge/TTOpen.v#L11), [replace_at](Bridge/TTOpen.v#L12), [env_rel](Bridge/TTOpen.v#L24), [Jopen](Bridge/TTOpen.v#L27).
- **Lemmas** — [comp_swap](Bridge/TTOpen.v#L15), [wrap_environment](Bridge/TTOpen.v#L29), [open_boundary](Bridge/TTOpen.v#L64).
- **Theorems** — [wrapped_contextual](Bridge/TTOpen.v#L80).

## [Bridge/TTSound.v](Bridge/TTSound.v)

- **Lemmas** — [ttfund_v](Bridge/TTSound.v#L13), [ttfund_c](Bridge/TTSound.v#L15), [native_context](Bridge/TTSound.v#L22), [observation](Bridge/TTSound.v#L55).
- **Theorems** — [native_sound](Bridge/TTSound.v#L68).

## [Bridge/TTSubst.v](Bridge/TTSubst.v)

- **Lemmas** — [present_kren](Bridge/TTSubst.v#L13), [present_kshift_V](Bridge/TTSubst.v#L39), [present_kshift_C](Bridge/TTSubst.v#L41), [present_kshiftc_V](Bridge/TTSubst.v#L43), [present_kshiftc_C](Bridge/TTSubst.v#L45), [present_ksubst](Bridge/TTSubst.v#L48), [present_kvinst](Bridge/TTSubst.v#L78), [present_kcinst](Bridge/TTSubst.v#L85), [kren](Bridge/TTSubst.v#L95), [kshift_V](Bridge/TTSubst.v#L101), [kshift_C](Bridge/TTSubst.v#L103), [kshiftc_V](Bridge/TTSubst.v#L105), [kshiftc_C](Bridge/TTSubst.v#L107), [ksubst](Bridge/TTSubst.v#L109), [kvinst](Bridge/TTSubst.v#L115), [kcinst](Bridge/TTSubst.v#L117).

## [Bridge/TTWrapper.v](Bridge/TTWrapper.v)

- **Definitions** — [wrapped_value](Bridge/TTWrapper.v#L15), [value_conversion](Bridge/TTWrapper.v#L20), [comp_conversion](Bridge/TTWrapper.v#L22).
- **Lemmas** — [convert_atomic_value](Bridge/TTWrapper.v#L26), [convert_atomic_comp](Bridge/TTWrapper.v#L33), [convert_thunk](Bridge/TTWrapper.v#L38), [rv_prod](Bridge/TTWrapper.v#L47), [convert_pair](Bridge/TTWrapper.v#L52), [convert_arrow](Bridge/TTWrapper.v#L73), [convert_allV](Bridge/TTWrapper.v#L85), [convert_allC](Bridge/TTWrapper.v#L94).
- **Theorems** — [wrapper_conversion](Bridge/TTWrapper.v#L102).

## [Bridge/WrapperSubst.v](Bridge/WrapperSubst.v)

- **Definitions** — [value](Bridge/WrapperSubst.v#L10), [comp](Bridge/WrapperSubst.v#L11), [push](Bridge/WrapperSubst.v#L12), [typeV](Bridge/WrapperSubst.v#L13), [typeC](Bridge/WrapperSubst.v#L14), [pair_sub](Bridge/WrapperSubst.v#L23), [app_under](Bridge/WrapperSubst.v#L48).
- **Records** — [closing](Bridge/WrapperSubst.v#L9).
- **Lemmas** — [comp_sub1](Bridge/WrapperSubst.v#L16), [comp_pair](Bridge/WrapperSubst.v#L25), [comp_arg](Bridge/WrapperSubst.v#L33), [comp_instC](Bridge/WrapperSubst.v#L41), [comp_instV](Bridge/WrapperSubst.v#L51), [subst_under_lamV](Bridge/WrapperSubst.v#L60), [pure_comp](Bridge/WrapperSubst.v#L71).

## [Ground/Outcomes.v](Ground/Outcomes.v)

- **Definitions** — [simulate_instance](Ground/Outcomes.v#L152), [final_instance](Ground/Outcomes.v#L153), [forward_observation](Ground/Outcomes.v#L154), [backward_observation](Ground/Outcomes.v#L155), [translated_ground_outcome](Ground/Outcomes.v#L156).
- **Lemmas** — [sub_beta](Ground/Outcomes.v#L10), [sub_beta2](Ground/Outcomes.v#L15), [sub_betaV](Ground/Outcomes.v#L21), [sub_betaC](Ground/Outcomes.v#L26), [step_instance](Ground/Outcomes.v#L31), [path_instance](Ground/Outcomes.v#L44), [advance_instance](Ground/Outcomes.v#L55), [simulate_open_instance](Ground/Outcomes.v#L62), [to_path](Ground/Outcomes.v#L70), [from_path](Ground/Outcomes.v#L72), [result_terminal](Ground/Outcomes.v#L77), [terminal_no_step](Ground/Outcomes.v#L79), [path_terminal_prefix](Ground/Outcomes.v#L82), [opaque_final_instance](Ground/Outcomes.v#L99), [opaque_forward_observation](Ground/Outcomes.v#L107), [terminal_path_eq](Ground/Outcomes.v#L118), [opaque_backward_observation](Ground/Outcomes.v#L121).
- **Theorems** — [translated_opaque_outcome](Ground/Outcomes.v#L141).

## [Ground/Simulation.v](Ground/Simulation.v)

- **Definitions** — [advances](Ground/Simulation.v#L31).
- **Inductive types and relations** — [residual](Ground/Simulation.v#L10), [path](Ground/Simulation.v#L18).
- **Lemmas** — [path_cat](Ground/Simulation.v#L23), [path_ctx](Ground/Simulation.v#L27), [advance1](Ground/Simulation.v#L32), [prefix_advance](Ground/Simulation.v#L35), [advance_ctx](Ground/Simulation.v#L39), [drop_shift](Ground/Simulation.v#L43), [prepare](Ground/Simulation.v#L46), [beta_fresh](Ground/Simulation.v#L58), [arg_inv](Ground/Simulation.v#L69), [comp_arg_inv](Ground/Simulation.v#L73).
- **Theorems** — [simulate_open_step](Ground/Simulation.v#L77), [simulate_step](Ground/Simulation.v#L115).

## [Ground/Translation.v](Ground/Translation.v)

- **Recursive definitions** — [cm_ind'](Ground/Translation.v#L9).
- **Lemmas** — [trt_ren](Ground/Translation.v#L12), [trt_subst](Ground/Translation.v#L30), [tr_vsub1](Ground/Translation.v#L47), [tr_vsub2](Ground/Translation.v#L49), [tr_tsubV](Ground/Translation.v#L51), [tr_tsubC](Ground/Translation.v#L53).
- **Explicit induction schemes** — [vl_ind'](Ground/Translation.v#L8).

## [Kripke/Predicates.v](Kripke/Predicates.v)

- **Definitions** — [absurd](Kripke/Predicates.v#L27), [imply](Kripke/Predicates.v#L28), [all_future](Kripke/Predicates.v#L31), [equiv_after](Kripke/Predicates.v#L34), [transport](Kripke/Predicates.v#L65), [logical_env](Kripke/Predicates.v#L70), [kinds](Kripke/Predicates.v#L71), [add_logical](Kripke/Predicates.v#L72), [programs](Kripke/Predicates.v#L99), [logicals](Kripke/Predicates.v#L101), [good_logical](Kripke/Predicates.v#L119), [forcing](Kripke/Predicates.v#L151).
- **Recursive definitions** — [carrier](Kripke/Predicates.v#L61), [default](Kripke/Predicates.v#L63), [same](Kripke/Predicates.v#L76), [respects](Kripke/Predicates.v#L82), [denote](Kripke/Predicates.v#L121).
- **Records** — [frame](Kripke/Predicates.v#L11), [truth](Kripke/Predicates.v#L21), [basis](Kripke/Predicates.v#L40), [extensional_basis](Kripke/Predicates.v#L155).
- **Lemmas** — [transport_id](Kripke/Predicates.v#L67), [respects_future](Kripke/Predicates.v#L94), [programs_future](Kripke/Predicates.v#L103), [logicals_future](Kripke/Predicates.v#L105), [programs_add](Kripke/Predicates.v#L108), [logicals_add](Kripke/Predicates.v#L111), [kinds_typed](Kripke/Predicates.v#L114), [per_exchange](Kripke/Predicates.v#L170), [ren_logical](Kripke/Predicates.v#L177), [shift_programs](Kripke/Predicates.v#L185), [shift_logicals](Kripke/Predicates.v#L192).
- **Theorems** — [logical_fundamental](Kripke/Predicates.v#L201).
- **Corollaries** — [leibniz_body](Kripke/Predicates.v#L240).

## [Logic/GroundContext.v](Logic/GroundContext.v)

- **Definitions** — [result_cm](Logic/GroundContext.v#L12), [ground_outcome](Logic/GroundContext.v#L14).
- **Lemmas** — [ground_active_type](Logic/GroundContext.v#L17), [context_match](Logic/GroundContext.v#L27).
- **Theorems** — [ground_context](Logic/GroundContext.v#L44).

## [Logic/Marked.v](Logic/Marked.v)

- **Definitions** — [result_cm](Logic/Marked.v#L6), [ground_outcome](Logic/Marked.v#L8), [mark_subs](Logic/Marked.v#L70).
- **Recursive definitions** — [markV_ind'](Logic/Marked.v#L49), [syntax_c_ind](Logic/Marked.v#L53).
- **Inductive types and relations** — [markC](Logic/Marked.v#L15), [markV](Logic/Marked.v#L37), [active](Logic/Marked.v#L131).
- **Lemmas** — [mark_refl](Logic/Marked.v#L56), [mark_ren](Logic/Marked.v#L60), [marks_upV](Logic/Marked.v#L74), [marks_upC](Logic/Marked.v#L77), [marks_up](Logic/Marked.v#L80), [mark_subst](Logic/Marked.v#L86), [mark_context](Logic/Marked.v#L96), [mark_vsubst1](Logic/Marked.v#L105), [mark_vsubst2](Logic/Marked.v#L112), [mark_tsubstV](Logic/Marked.v#L119), [mark_tsubstC](Logic/Marked.v#L122), [control_step](Logic/Marked.v#L142), [at_terminal](Logic/Marked.v#L172), [trace_match](Logic/Marked.v#L191), [context_match](Logic/Marked.v#L212).
- **Explicit induction schemes** — [markC_ind'](Logic/Marked.v#L48), [syntax_v_ind](Logic/Marked.v#L52).

## [Logic/Opaque.v](Logic/Opaque.v)

- **Definitions** — [opaque_context](Logic/Opaque.v#L8).
- **Lemmas** — [opaque_nil](Logic/Opaque.v#L11), [opaque_bool](Logic/Opaque.v#L20), [opaque_thunk](Logic/Opaque.v#L22), [opaque_pair](Logic/Opaque.v#L25), [opaque_terminal_obs](Logic/Opaque.v#L29).
- **Theorems** — [opaque_progress](Logic/Opaque.v#L33).

## [Logic/Pull/Addresses.v](Logic/Pull/Addresses.v)

- **Definitions** — [logical](Logic/Pull/Addresses.v#L6), [physical](Logic/Pull/Addresses.v#L7), [keys](Logic/Pull/Addresses.v#L11), [older](Logic/Pull/Addresses.v#L12), [good_keys](Logic/Pull/Addresses.v#L13).
- **Lemmas** — [logical_physical](Logic/Pull/Addresses.v#L8), [good_empty](Logic/Pull/Addresses.v#L14), [good_push](Logic/Pull/Addresses.v#L16), [map_unique](Logic/Pull/Addresses.v#L24).

## [Logic/Pull/Bidirectional.v](Logic/Pull/Bidirectional.v)

- **Definitions** — [table](Logic/Pull/Bidirectional.v#L10), [dialogue](Logic/Pull/Bidirectional.v#L49), [move](Logic/Pull/Bidirectional.v#L50), [offer](Logic/Pull/Bidirectional.v#L52), [authorize](Logic/Pull/Bidirectional.v#L54), [internal](Logic/Pull/Bidirectional.v#L57), [generate](Logic/Pull/Bidirectional.v#L58), [miss](Logic/Pull/Bidirectional.v#L59), [pull](Logic/Pull/Bidirectional.v#L60), [push](Logic/Pull/Bidirectional.v#L61), [take](Logic/Pull/Bidirectional.v#L62), [deliver](Logic/Pull/Bidirectional.v#L63), [start](Logic/Pull/Bidirectional.v#L68), [recorded](Logic/Pull/Bidirectional.v#L84), [linked](Logic/Pull/Bidirectional.v#L85), [coherent](Logic/Pull/Bidirectional.v#L92).
- **Inductive types and relations** — [ticket](Logic/Pull/Bidirectional.v#L8), [Label.packet](Logic/Pull/Bidirectional.v#L13), [interaction](Logic/Pull/Bidirectional.v#L27), [run](Logic/Pull/Bidirectional.v#L65).
- **Records** — [cell](Logic/Pull/Bidirectional.v#L9), [state](Logic/Pull/Bidirectional.v#L11).
- **Lemmas** — [same_keys](Logic/Pull/Bidirectional.v#L73), [lookup](Logic/Pull/Bidirectional.v#L94), [equal_inspections](Logic/Pull/Bidirectional.v#L96), [after_hit](Logic/Pull/Bidirectional.v#L101), [run_preserves](Logic/Pull/Bidirectional.v#L133).
- **Theorems** — [preserves](Logic/Pull/Bidirectional.v#L108), [reflects](Logic/Pull/Bidirectional.v#L136).

## [Logic/Pull/Charts.v](Logic/Pull/Charts.v)

- **Definitions** — [valuation](Logic/Pull/Charts.v#L10), [width](Logic/Pull/Charts.v#L14), [label](Logic/Pull/Charts.v#L15), [supported](Logic/Pull/Charts.v#L16), [routed](Logic/Pull/Charts.v#L17), [route](Logic/Pull/Charts.v#L19), [mix](Logic/Pull/Charts.v#L20), [install](Logic/Pull/Charts.v#L22), [stay](Logic/Pull/Charts.v#L75).
- **Inductive types and relations** — [action](Logic/Pull/Charts.v#L56).
- **Records** — [point](Logic/Pull/Charts.v#L11), [birth_chart](Logic/Pull/Charts.v#L25), [test_chart](Logic/Pull/Charts.v#L40), [walk](Logic/Pull/Charts.v#L68).

## [Logic/Pull/Completeness.v](Logic/Pull/Completeness.v)

- **Theorems** — [complete](Logic/Pull/Completeness.v#L10), [observation_iff_schedule](Logic/Pull/Completeness.v#L17).

## [Logic/Pull/Machine.v](Logic/Pull/Machine.v)

- **Definitions** — [erase](Logic/Pull/Machine.v#L11), [rename_frame](Logic/Pull/Machine.v#L12), [ordinary](Logic/Pull/Machine.v#L25), [create_redex](Logic/Pull/Machine.v#L37), [give](Logic/Pull/Machine.v#L38), [cast_redex](Logic/Pull/Machine.v#L43), [resume](Logic/Pull/Machine.v#L45), [here](Logic/Pull/Machine.v#L94), [good_birth](Logic/Pull/Machine.v#L95).
- **Recursive definitions** — [active_head](Logic/Pull/Machine.v#L20).
- **Records** — [creation](Logic/Pull/Machine.v#L34), [inspection](Logic/Pull/Machine.v#L39).
- **Lemmas** — [rename_spine](Logic/Pull/Machine.v#L14), [renamed_strict](Logic/Pull/Machine.v#L18), [head_spine](Logic/Pull/Machine.v#L21), [ordinary_under](Logic/Pull/Machine.v#L26), [cast_meter](Logic/Pull/Machine.v#L46), [birth_meter](Logic/Pull/Machine.v#L48), [native_create](Logic/Pull/Machine.v#L50), [native_miss](Logic/Pull/Machine.v#L54), [native_hit](Logic/Pull/Machine.v#L58), [same_payload](Logic/Pull/Machine.v#L62), [same_resume](Logic/Pull/Machine.v#L66), [zero_from_cast](Logic/Pull/Machine.v#L71), [unique_inspection](Logic/Pull/Machine.v#L73), [snoc](Logic/Pull/Machine.v#L85), [birth_reached](Logic/Pull/Machine.v#L96).

## [Logic/Pull/Routing.v](Logic/Pull/Routing.v)

- **Definitions** — [predecessor](Logic/Pull/Routing.v#L18), [extends](Logic/Pull/Routing.v#L80), [valid](Logic/Pull/Routing.v#L87), [registered](Logic/Pull/Routing.v#L91), [archive](Logic/Pull/Routing.v#L93), [at_point](Logic/Pull/Routing.v#L133), [endpoint](Logic/Pull/Routing.v#L138), [advance](Logic/Pull/Routing.v#L140), [single_step](Logic/Pull/Routing.v#L144), [first_slot](Logic/Pull/Routing.v#L195), [other_slot](Logic/Pull/Routing.v#L196), [offered](Logic/Pull/Routing.v#L197), [filled](Logic/Pull/Routing.v#L268).
- **Inductive types and relations** — [ancestor](Logic/Pull/Routing.v#L52).
- **Lemmas** — [port_origin](Logic/Pull/Routing.v#L24), [grows](Logic/Pull/Routing.v#L36), [grows_to](Logic/Pull/Routing.v#L44), [ancestor_forward](Logic/Pull/Routing.v#L56), [ancestor_last](Logic/Pull/Routing.v#L58), [ancestor_self](Logic/Pull/Routing.v#L61), [old_has_ancestor](Logic/Pull/Routing.v#L66), [ancestor_start_live](Logic/Pull/Routing.v#L77), [extends_refl](Logic/Pull/Routing.v#L81), [extends_cons](Logic/Pull/Routing.v#L83), [extends_trans](Logic/Pull/Routing.v#L85), [valid_grows](Logic/Pull/Routing.v#L89), [registered_grows](Logic/Pull/Routing.v#L94), [register](Logic/Pull/Routing.v#L96), [record_origin](Logic/Pull/Routing.v#L101), [valid_install](Logic/Pull/Routing.v#L106), [original_key](Logic/Pull/Routing.v#L114), [valid_route](Logic/Pull/Routing.v#L122), [valid_mix](Logic/Pull/Routing.v#L126), [one](Logic/Pull/Routing.v#L134), [append_run](Logic/Pull/Routing.v#L136), [quiet_step](Logic/Pull/Routing.v#L148), [birth_step](Logic/Pull/Routing.v#L158), [miss_step](Logic/Pull/Routing.v#L178), [first_live](Logic/Pull/Routing.v#L198), [other_live](Logic/Pull/Routing.v#L200), [slots_agree](Logic/Pull/Routing.v#L202), [rewind](Logic/Pull/Routing.v#L206), [prepare_other](Logic/Pull/Routing.v#L228), [rendezvous](Logic/Pull/Routing.v#L270), [hit_step](Logic/Pull/Routing.v#L287), [at_home](Logic/Pull/Routing.v#L301).
- **Theorems** — [cover](Logic/Pull/Routing.v#L308), [routing_complete](Logic/Pull/Routing.v#L326).
- **Abbreviations** — [P](Logic/Pull/Routing.v#L49), [E](Logic/Pull/Routing.v#L50).

## [Logic/Pull/Traces.v](Logic/Pull/Traces.v)

- **Definitions** — [before](Logic/Pull/Traces.v#L13), [after](Logic/Pull/Traces.v#L14), [checking](Logic/Pull/Traces.v#L15), [result](Logic/Pull/Traces.v#L16), [lift_frame](Logic/Pull/Traces.v#L26), [widen_birth](Logic/Pull/Traces.v#L27), [widen_test](Logic/Pull/Traces.v#L28), [opaque_payload](Logic/Pull/Traces.v#L73), [clean](Logic/Pull/Traces.v#L74), [update](Logic/Pull/Traces.v#L93), [rename_birth](Logic/Pull/Traces.v#L109), [rename_test](Logic/Pull/Traces.v#L111).
- **Inductive types and relations** — [action](Logic/Pull/Traces.v#L18).
- **Records** — [conf](Logic/Pull/Traces.v#L12), [trace](Logic/Pull/Traces.v#L77).
- **Lemmas** — [extended_stack](Logic/Pull/Traces.v#L30), [framed_action](Logic/Pull/Traces.v#L32), [action_of_step](Logic/Pull/Traces.v#L56), [grows](Logic/Pull/Traces.v#L68), [grows_to](Logic/Pull/Traces.v#L83), [atoms_compose](Logic/Pull/Traces.v#L86), [atoms_ext](Logic/Pull/Traces.v#L90), [update_same](Logic/Pull/Traces.v#L94), [update_other](Logic/Pull/Traces.v#L96), [update_supported](Logic/Pull/Traces.v#L98), [at_birth](Logic/Pull/Traces.v#L113), [after_birth](Logic/Pull/Traces.v#L115), [at_cast](Logic/Pull/Traces.v#L117), [on_success](Logic/Pull/Traces.v#L119), [same_spine](Logic/Pull/Traces.v#L121), [birth_ext](Logic/Pull/Traces.v#L128), [receiver_live](Logic/Pull/Traces.v#L134).

## [Logic/State/Coordinates.v](Logic/State/Coordinates.v)

- **Definitions** — [bounded](Logic/State/Coordinates.v#L29), [fixes_below](Logic/State/Coordinates.v#L30), [labels_frame](Logic/State/Coordinates.v#L81), [number_frame](Logic/State/Coordinates.v#L82), [number_birth](Logic/State/Coordinates.v#L126), [birth_at](Logic/State/Coordinates.v#L134), [after_payload](Logic/State/Coordinates.v#L138), [after_yes](Logic/State/Coordinates.v#L139), [after_no](Logic/State/Coordinates.v#L140), [number_test](Logic/State/Coordinates.v#L141), [test_at](Logic/State/Coordinates.v#L151), [in_payload](Logic/State/Coordinates.v#L155), [merged](Logic/State/Coordinates.v#L156), [old_width](Logic/State/Coordinates.v#L245), [newborn](Logic/State/Coordinates.v#L246), [extend_birth](Logic/State/Coordinates.v#L247), [missed](Logic/State/Coordinates.v#L266), [opened](Logic/State/Coordinates.v#L267).
- **Recursive definitions** — [labels_spine](Logic/State/Coordinates.v#L83), [number_spine](Logic/State/Coordinates.v#L85).
- **Lemmas** — [atoms_id](Logic/State/Coordinates.v#L14), [map_fixed](Logic/State/Coordinates.v#L16), [in_labelsC](Logic/State/Coordinates.v#L19), [bounded_iff](Logic/State/Coordinates.v#L31), [bounded_number](Logic/State/Coordinates.v#L40), [owner_bound](Logic/State/Coordinates.v#L42), [owner_map](Logic/State/Coordinates.v#L44), [recolor_result](Logic/State/Coordinates.v#L50), [ordinary_reflect](Logic/State/Coordinates.v#L54), [ordinary_bounded](Logic/State/Coordinates.v#L67), [ordinary_positions](Logic/State/Coordinates.v#L73), [strict_number_frame](Logic/State/Coordinates.v#L87), [strict_number_spine](Logic/State/Coordinates.v#L89), [labels_perform](Logic/State/Coordinates.v#L91), [number_perform](Logic/State/Coordinates.v#L93), [labels_execute](Logic/State/Coordinates.v#L96), [number_execute](Logic/State/Coordinates.v#L101), [labels_number_frame](Logic/State/Coordinates.v#L108), [labels_number_spine](Logic/State/Coordinates.v#L110), [rename_frame_on](Logic/State/Coordinates.v#L112), [rename_spine_on](Logic/State/Coordinates.v#L114), [spine_ext](Logic/State/Coordinates.v#L116), [cm_ext](Logic/State/Coordinates.v#L119), [vl_ext](Logic/State/Coordinates.v#L122), [birth_number](Logic/State/Coordinates.v#L128), [numbered_birth_strict](Logic/State/Coordinates.v#L132), [birth_draw](Logic/State/Coordinates.v#L135), [test_number](Logic/State/Coordinates.v#L144), [numbered_test_strict](Logic/State/Coordinates.v#L149), [test_draw](Logic/State/Coordinates.v#L152), [from_payload](Logic/State/Coordinates.v#L157), [payload_coords](Logic/State/Coordinates.v#L159), [branch_coords](Logic/State/Coordinates.v#L165), [spine_coords](Logic/State/Coordinates.v#L171), [resume_merge](Logic/State/Coordinates.v#L177), [spine_length](Logic/State/Coordinates.v#L187), [split_spines](Logic/State/Coordinates.v#L189), [birth_static](Logic/State/Coordinates.v#L196), [test_static](Logic/State/Coordinates.v#L202), [birth_strict](Logic/State/Coordinates.v#L208), [test_strict](Logic/State/Coordinates.v#L210), [birth_spine_length](Logic/State/Coordinates.v#L212), [test_spine_length](Logic/State/Coordinates.v#L214), [original_birth](Logic/State/Coordinates.v#L216), [original_test](Logic/State/Coordinates.v#L220), [birth_extends](Logic/State/Coordinates.v#L224), [test_extends](Logic/State/Coordinates.v#L230), [identity_spine](Logic/State/Coordinates.v#L236), [identity_birth](Logic/State/Coordinates.v#L238), [identity_test](Logic/State/Coordinates.v#L240), [birth_polynomial](Logic/State/Coordinates.v#L248), [newborn_bounded](Logic/State/Coordinates.v#L255), [newborn_native](Logic/State/Coordinates.v#L261), [miss_polynomial](Logic/State/Coordinates.v#L268), [open_polynomial](Logic/State/Coordinates.v#L271), [miss_native](Logic/State/Coordinates.v#L274), [open_native](Logic/State/Coordinates.v#L277), [miss_bounded](Logic/State/Coordinates.v#L280), [open_bounded](Logic/State/Coordinates.v#L284), [receiver_label](Logic/State/Coordinates.v#L288), [sender_label](Logic/State/Coordinates.v#L290), [two_labels](Logic/State/Coordinates.v#L292).

## [Logic/State/NativeCharts.v](Logic/State/NativeCharts.v)

- **Definitions** — [node](Logic/State/NativeCharts.v#L14), [new_source](Logic/State/NativeCharts.v#L24), [new_chart](Logic/State/NativeCharts.v#L29), [chart_for_test](Logic/State/NativeCharts.v#L53), [stationary](Logic/State/NativeCharts.v#L96), [add_point](Logic/State/NativeCharts.v#L97).
- **Lemmas** — [map_width](Logic/State/NativeCharts.v#L15), [image_routed](Logic/State/NativeCharts.v#L17), [install_new](Logic/State/NativeCharts.v#L26), [native_charts](Logic/State/NativeCharts.v#L69), [typed_live](Logic/State/NativeCharts.v#L92), [chart_run](Logic/State/NativeCharts.v#L103).
- **Theorems** — [native_walk](Logic/State/NativeCharts.v#L114).

## [Logic/State/Occurrences.v](Logic/State/Occurrences.v)

- **Definitions** — [enumerate](Logic/State/Occurrences.v#L62), [enumerateV](Logic/State/Occurrences.v#L63), [owner](Logic/State/Occurrences.v#L64), [ownerV](Logic/State/Occurrences.v#L65), [agrees](Logic/State/Occurrences.v#L89), [paintC](Logic/State/Occurrences.v#L115), [paintV](Logic/State/Occurrences.v#L116), [same_on](Logic/State/Occurrences.v#L143).
- **Recursive definitions** — [labelsV](Logic/State/Occurrences.v#L12), [labelsC](Logic/State/Occurrences.v#L19), [numberV](Logic/State/Occurrences.v#L31), [numberC](Logic/State/Occurrences.v#L39).
- **Lemmas** — [labels_map](Logic/State/Occurrences.v#L67), [number_map](Logic/State/Occurrences.v#L72), [labels_number](Logic/State/Occurrences.v#L80), [agrees_left](Logic/State/Occurrences.v#L91), [agrees_right](Logic/State/Occurrences.v#L95), [recover](Logic/State/Occurrences.v#L101), [own](Logic/State/Occurrences.v#L108), [paintC_owner](Logic/State/Occurrences.v#L118), [paintV_owner](Logic/State/Occurrences.v#L120), [paintC_map](Logic/State/Occurrences.v#L122), [paintV_map](Logic/State/Occurrences.v#L124), [labels_paintC](Logic/State/Occurrences.v#L126), [labels_paintV](Logic/State/Occurrences.v#L128), [paintC_length](Logic/State/Occurrences.v#L130), [paintV_length](Logic/State/Occurrences.v#L132), [recolorC](Logic/State/Occurrences.v#L134), [recolorV](Logic/State/Occurrences.v#L136), [recover_shapeC](Logic/State/Occurrences.v#L138), [recover_shapeV](Logic/State/Occurrences.v#L140), [same_on_left](Logic/State/Occurrences.v#L144), [same_on_right](Logic/State/Occurrences.v#L146), [atoms_on](Logic/State/Occurrences.v#L148), [paintC_ext](Logic/State/Occurrences.v#L155), [paintV_ext](Logic/State/Occurrences.v#L160), [index_paintC](Logic/State/Occurrences.v#L165), [index_paintV](Logic/State/Occurrences.v#L172).
- **Corollaries** — [recoverC](Logic/State/Occurrences.v#L110), [recoverV](Logic/State/Occurrences.v#L112).

## [Logic/Worlds/CastDepth.v](Logic/Worlds/CastDepth.v)

- **Definitions** — [at_cost](Logic/Worlds/CastDepth.v#L26), [compare](Logic/Worlds/CastDepth.v#L27).
- **Recursive definitions** — [cast_cost](Logic/Worlds/CastDepth.v#L11).
- **Inductive types and relations** — [path](Logic/Worlds/CastDepth.v#L17).
- **Lemmas** — [forget_cost](Logic/Worlds/CastDepth.v#L21), [measure](Logic/Worlds/CastDepth.v#L23), [zero](Logic/Worlds/CastDepth.v#L30), [weaken_depth](Logic/Worlds/CastDepth.v#L32), [compare_refl](Logic/Worlds/CastDepth.v#L34), [compare_sym](Logic/Worlds/CastDepth.v#L36), [compare_trans](Logic/Worlds/CastDepth.v#L38), [cost_after_step](Logic/Worlds/CastDepth.v#L46), [after_silent](Logic/Worlds/CastDepth.v#L57), [guard](Logic/Worlds/CastDepth.v#L60), [strict_cost](Logic/Worlds/CastDepth.v#L69), [under_strict](Logic/Worlds/CastDepth.v#L71), [silent_prefix](Logic/Worlds/CastDepth.v#L74), [atoms_cost](Logic/Worlds/CastDepth.v#L80), [replay_cost](Logic/Worlds/CastDepth.v#L82), [reflect_cost](Logic/Worlds/CastDepth.v#L90).
- **Theorems** — [depth_adequate](Logic/Worlds/CastDepth.v#L40), [compare_replay](Logic/Worlds/CastDepth.v#L99).

## [Logic/Worlds/SourceClosure.v](Logic/Worlds/SourceClosure.v)

- **Definitions** — [comp_eq](Logic/Worlds/SourceClosure.v#L27), [takes](Logic/Worlds/SourceClosure.v#L28), [full](Logic/Worlds/SourceClosure.v#L56), [mixed](Logic/Worlds/SourceClosure.v#L57), [actual_v](Logic/Worlds/SourceClosure.v#L177), [actual_c](Logic/Worlds/SourceClosure.v#L178), [value_object](Logic/Worlds/SourceClosure.v#L179), [comp_object](Logic/Worlds/SourceClosure.v#L182).
- **Lemmas** — [run_join](Logic/Worlds/SourceClosure.v#L10), [legal_nil](Logic/Worlds/SourceClosure.v#L12), [legal_arg](Logic/Worlds/SourceClosure.v#L14), [legal_tv](Logic/Worlds/SourceClosure.v#L16), [legal_tc](Logic/Worlds/SourceClosure.v#L18), [legal_join](Logic/Worlds/SourceClosure.v#L20), [lift_double](Logic/Worlds/SourceClosure.v#L30), [lift_relative](Logic/Worlds/SourceClosure.v#L41), [specialize_v](Logic/Worlds/SourceClosure.v#L60), [specialize_c](Logic/Worlds/SourceClosure.v#L66), [future_law](Logic/Worlds/SourceClosure.v#L72), [takes_arg](Logic/Worlds/SourceClosure.v#L74), [takes_v](Logic/Worlds/SourceClosure.v#L81), [takes_c](Logic/Worlds/SourceClosure.v#L88), [takes_v_eq](Logic/Worlds/SourceClosure.v#L91), [takes_c_eq](Logic/Worlds/SourceClosure.v#L95), [support_run](Logic/Worlds/SourceClosure.v#L98), [defined_left](Logic/Worlds/SourceClosure.v#L100), [defined_right](Logic/Worlds/SourceClosure.v#L102), [all_closure](Logic/Worlds/SourceClosure.v#L104).
- **Abbreviations** — [semc](Logic/Worlds/SourceClosure.v#L25), [semv](Logic/Worlds/SourceClosure.v#L26).

## [Logic/Worlds/SourceSite.v](Logic/Worlds/SourceSite.v)

- **Definitions** — [property](Logic/Worlds/SourceSite.v#L18), [monotone](Logic/Worlds/SourceSite.v#L19), [contain](Logic/Worlds/SourceSite.v#L20), [converse](Logic/Worlds/SourceSite.v#L21), [support_pair](Logic/Worlds/SourceSite.v#L22), [sc](Logic/Worlds/SourceSite.v#L23), [sv](Logic/Worlds/SourceSite.v#L24), [legal](Logic/Worlds/SourceSite.v#L25), [passes](Logic/Worlds/SourceSite.v#L33), [perp](Logic/Worlds/SourceSite.v#L34), [tests](Logic/Worlds/SourceSite.v#L36), [stable](Logic/Worlds/SourceSite.v#L38), [double](Logic/Worlds/SourceSite.v#L40), [relative](Logic/Worlds/SourceSite.v#L41), [closed](Logic/Worlds/SourceSite.v#L42), [vsat](Logic/Worlds/SourceSite.v#L110), [csat](Logic/Worlds/SourceSite.v#L111).
- **Records** — [site](Logic/Worlds/SourceSite.v#L10), [vobject](Logic/Worlds/SourceSite.v#L95), [cobject](Logic/Worlds/SourceSite.v#L100).
- **Lemmas** — [legal_next](Logic/Worlds/SourceSite.v#L26), [sc_next](Logic/Worlds/SourceSite.v#L28), [sv_next](Logic/Worlds/SourceSite.v#L30), [perp_mono](Logic/Worlds/SourceSite.v#L45), [tests_mono](Logic/Worlds/SourceSite.v#L47), [double_intro](Logic/Worlds/SourceSite.v#L49), [relative_intro](Logic/Worlds/SourceSite.v#L53), [from_double](Logic/Worlds/SourceSite.v#L57), [tests_sym](Logic/Worlds/SourceSite.v#L60), [tests_trans](Logic/Worlds/SourceSite.v#L64), [rel_tests_sat](Logic/Worlds/SourceSite.v#L70), [double_refl_tests](Logic/Worlds/SourceSite.v#L78), [relative_id](Logic/Worlds/SourceSite.v#L88), [vself](Logic/Worlds/SourceSite.v#L112), [cself](Logic/Worlds/SourceSite.v#L114), [cself_closed](Logic/Worlds/SourceSite.v#L116).
- **Abbreviations** — [world](Logic/Worlds/SourceSite.v#L17).

## [Logic/Worlds/SourceTypes.v](Logic/Worlds/SourceTypes.v)

- **Definitions** — [diagonal](Logic/Worlds/SourceTypes.v#L22), [add_v](Logic/Worlds/SourceTypes.v#L23), [add_c](Logic/Worlds/SourceTypes.v#L24), [bind_v](Logic/Worlds/SourceTypes.v#L25), [bind_c](Logic/Worlds/SourceTypes.v#L26), [scoped](Logic/Worlds/SourceTypes.v#L27), [value_span](Logic/Worlds/SourceTypes.v#L29), [comp_span](Logic/Worlds/SourceTypes.v#L30), [at_name](Logic/Worlds/SourceTypes.v#L31), [case_code](Logic/Worlds/SourceTypes.v#L35), [package_code](Logic/Worlds/SourceTypes.v#L36), [same_key](Logic/Worlds/SourceTypes.v#L37), [future_env](Logic/Worlds/SourceTypes.v#L69), [same_at](Logic/Worlds/SourceTypes.v#L97), [reflv](Logic/Worlds/SourceTypes.v#L134), [reflc](Logic/Worlds/SourceTypes.v#L135), [lawful](Logic/Worlds/SourceTypes.v#L140), [mirrors](Logic/Worlds/SourceTypes.v#L216).
- **Recursive definitions** — [value](Logic/Worlds/SourceTypes.v#L44), [comp](Logic/Worlds/SourceTypes.v#L51).
- **Records** — [assignment](Logic/Worlds/SourceTypes.v#L14), [env](Logic/Worlds/SourceTypes.v#L18).
- **Lemmas** — [key_trans](Logic/Worlds/SourceTypes.v#L39), [key_sym](Logic/Worlds/SourceTypes.v#L41), [value_support](Logic/Worlds/SourceTypes.v#L65), [comp_support](Logic/Worlds/SourceTypes.v#L67), [future_diag](Logic/Worlds/SourceTypes.v#L70), [future_v](Logic/Worlds/SourceTypes.v#L72), [future_c](Logic/Worlds/SourceTypes.v#L74), [interpretation_future](Logic/Worlds/SourceTypes.v#L76), [same_next](Logic/Worlds/SourceTypes.v#L100), [same_v](Logic/Worlds/SourceTypes.v#L103), [same_c](Logic/Worlds/SourceTypes.v#L106), [interpretation_ext](Logic/Worlds/SourceTypes.v#L109), [bind_diag_v](Logic/Worlds/SourceTypes.v#L136), [bind_diag_c](Logic/Worlds/SourceTypes.v#L138), [lawful_diag](Logic/Worlds/SourceTypes.v#L143), [lawful_v](Logic/Worlds/SourceTypes.v#L145), [lawful_c](Logic/Worlds/SourceTypes.v#L147), [interpretation_saturated](Logic/Worlds/SourceTypes.v#L150), [vspan_swap](Logic/Worlds/SourceTypes.v#L199), [cspan_swap](Logic/Worlds/SourceTypes.v#L206), [mirrors_inv](Logic/Worlds/SourceTypes.v#L218), [mirrors_v](Logic/Worlds/SourceTypes.v#L220), [mirrors_c](Logic/Worlds/SourceTypes.v#L223), [mirrors_diag](Logic/Worlds/SourceTypes.v#L226), [interpretation_swap](Logic/Worlds/SourceTypes.v#L228).
- **Theorems** — [value_per](Logic/Worlds/SourceTypes.v#L254), [comp_per](Logic/Worlds/SourceTypes.v#L257).

## [Logic/Worlds/Staging.v](Logic/Worlds/Staging.v)

- **Definitions** — [strict](Logic/Worlds/Staging.v#L13), [tested_equal](Logic/Worlds/Staging.v#L99).
- **Recursive definitions** — [prepare](Logic/Worlds/Staging.v#L15).
- **Lemmas** — [strict_step](Logic/Worlds/Staging.v#L26), [strict_steps](Logic/Worlds/Staging.v#L29), [steps_join](Logic/Worlds/Staging.v#L32), [staging](Logic/Worlds/Staging.v#L35), [support_v_grows](Logic/Worlds/Staging.v#L48), [support_c_grows](Logic/Worlds/Staging.v#L50), [support_stack_grows](Logic/Worlds/Staging.v#L52), [staged_support](Logic/Worlds/Staging.v#L56), [atoms_perform](Logic/Worlds/Staging.v#L69), [support_execute](Logic/Worlds/Staging.v#L72), [observe_prefix](Logic/Worlds/Staging.v#L79), [garbage](Logic/Worlds/Staging.v#L88), [tested_expand](Logic/Worlds/Staging.v#L101), [tested_private](Logic/Worlds/Staging.v#L111).
- **Theorems** — [closed_left](Logic/Worlds/Staging.v#L125), [closed_replace](Logic/Worlds/Staging.v#L131).

## [Logic/Worlds/Support.v](Logic/Worlds/Support.v)

- **Definitions** — [bounded](Logic/Worlds/Support.v#L10).
- **Lemmas** — [bounded_vl](Logic/Worlds/Support.v#L11), [bounded_tv](Logic/Worlds/Support.v#L16), [bounded_tc](Logic/Worlds/Support.v#L18), [fpl_support](Logic/Worlds/Support.v#L21), [no_source_names](Logic/Worlds/Support.v#L36), [bounded_map](Logic/Worlds/Support.v#L40), [source_support_v](Logic/Worlds/Support.v#L42), [source_support_c](Logic/Worlds/Support.v#L45), [typed_support](Logic/Worlds/Support.v#L49).

## [Logic/Worlds/Testing.v](Logic/Worlds/Testing.v)

- **Definitions** — [perform](Logic/Worlds/Testing.v#L18), [stack](Logic/Worlds/Testing.v#L25), [fixes](Logic/Worlds/Testing.v#L28), [supported_v](Logic/Worlds/Testing.v#L29), [supported_c](Logic/Worlds/Testing.v#L30), [supported_frame](Logic/Worlds/Testing.v#L31), [supported_stack](Logic/Worlds/Testing.v#L32), [relation](Logic/Worlds/Testing.v#L33), [equivalent](Logic/Worlds/Testing.v#L34), [rev](Logic/Worlds/Testing.v#L35), [symmetric](Logic/Worlds/Testing.v#L36), [transitive](Logic/Worlds/Testing.v#L37), [saturated](Logic/Worlds/Testing.v#L38), [observe](Logic/Worlds/Testing.v#L41), [dual](Logic/Worlds/Testing.v#L49), [probe](Logic/Worlds/Testing.v#L52), [perp](Logic/Worlds/Testing.v#L53), [TT](Logic/Worlds/Testing.v#L54), [stable](Logic/Worlds/Testing.v#L57), [relative](Logic/Worlds/Testing.v#L59), [closed](Logic/Worlds/Testing.v#L62), [pairs_of_heaps](Logic/Worlds/Testing.v#L128).
- **Recursive definitions** — [execute](Logic/Worlds/Testing.v#L26).
- **Inductive types and relations** — [frame](Logic/Worlds/Testing.v#L12).
- **Records** — [geometry](Logic/Worlds/Testing.v#L112).
- **Lemmas** — [obs_refl](Logic/Worlds/Testing.v#L42), [obs_sym](Logic/Worlds/Testing.v#L44), [obs_trans](Logic/Worlds/Testing.v#L46), [double_incl](Logic/Worlds/Testing.v#L65), [relative_incl](Logic/Worlds/Testing.v#L67), [double_idempotent](Logic/Worlds/Testing.v#L69), [relative_idempotent](Logic/Worlds/Testing.v#L71), [relative_saturation](Logic/Worlds/Testing.v#L77), [double_sym](Logic/Worlds/Testing.v#L84), [double_trans](Logic/Worlds/Testing.v#L89), [prepend_closed](Logic/Worlds/Testing.v#L99), [relative_reversed](Logic/Worlds/Testing.v#L137), [close_converse](Logic/Worlds/Testing.v#L143), [stable_perp_left](Logic/Worlds/Testing.v#L147), [relative_identity](Logic/Worlds/Testing.v#L153), [double_frame](Logic/Worlds/Testing.v#L161), [relative_frame](Logic/Worlds/Testing.v#L171), [double_relative](Logic/Worlds/Testing.v#L184).

## [Nominal/Replay.v](Nominal/Replay.v)

- **Definitions** — [sub_names](Nominal/Replay.v#L38), [injective](Nominal/Replay.v#L58), [future](Nominal/Replay.v#L59), [fun_redex](Nominal/Replay.v#L80), [tyV_redex](Nominal/Replay.v#L81), [tyC_redex](Nominal/Replay.v#L82), [observation](Nominal/Replay.v#L151), [reaches](Nominal/Replay.v#L152), [agree_observations](Nominal/Replay.v#L153), [continue_names](Nominal/Replay.v#L182).
- **Recursive definitions** — [atomsV](Nominal/Replay.v#L10), [atomsC](Nominal/Replay.v#L18), [cm_atoms_ind](Nominal/Replay.v#L30), [ready](Nominal/Replay.v#L83).
- **Inductive types and relations** — [observed](Nominal/Replay.v#L150).
- **Lemmas** — [atoms_ren](Nominal/Replay.v#L33), [sub_names_vl](Nominal/Replay.v#L39), [sub_names_vty](Nominal/Replay.v#L41), [sub_names_cty](Nominal/Replay.v#L43), [atoms_sub](Nominal/Replay.v#L45), [atoms_vsubst1](Nominal/Replay.v#L49), [atoms_vsubst2](Nominal/Replay.v#L51), [atoms_tsubstV](Nominal/Replay.v#L53), [atoms_tsubstC](Nominal/Replay.v#L55), [current_name](Nominal/Replay.v#L60), [future_push](Nominal/Replay.v#L62), [renaming_ready](Nominal/Replay.v#L95), [step_ready](Nominal/Replay.v#L101), [ready_step](Nominal/Replay.v#L103), [replay_steps](Nominal/Replay.v#L131), [reflect_steps](Nominal/Replay.v#L139), [atoms_observation](Nominal/Replay.v#L154), [observation_reflects](Nominal/Replay.v#L156), [continue_injective](Nominal/Replay.v#L183), [continue_future](Nominal/Replay.v#L195).
- **Theorems** — [replay_step](Nominal/Replay.v#L66), [reflect_step](Nominal/Replay.v#L121), [replay_observations](Nominal/Replay.v#L158), [splice_observations](Nominal/Replay.v#L171).
- **Explicit induction schemes** — [vl_atoms_ind](Nominal/Replay.v#L30).

## [Operational/Approximants.v](Operational/Approximants.v)

- **Definitions** — [loop](Operational/Approximants.v#L10), [related_sub](Operational/Approximants.v#L89), [weak_step](Operational/Approximants.v#L177), [final](Operational/Approximants.v#L220), [reached](Operational/Approximants.v#L221), [compatible](Operational/Approximants.v#L229), [limit](Operational/Approximants.v#L230), [chain_closed](Operational/Approximants.v#L265), [observational](Operational/Approximants.v#L267), [contextual_observations](Operational/Approximants.v#L308), [token](Operational/Approximants.v#L335), [check_same](Operational/Approximants.v#L336), [once](Operational/Approximants.v#L337), [twice](Operational/Approximants.v#L338), [audit_relation](Operational/Approximants.v#L348).
- **Recursive definitions** — [approximate](Operational/Approximants.v#L11), [comp_ap_ind'](Operational/Approximants.v#L69), [vctx_ind_ap](Operational/Approximants.v#L256).
- **Inductive types and relations** — [val_ap](Operational/Approximants.v#L39), [comp_ap](Operational/Approximants.v#L47), [event](Operational/Approximants.v#L219).
- **Lemmas** — [subst_approx](Operational/Approximants.v#L17), [ren_beta](Operational/Approximants.v#L25), [ren_approx](Operational/Approximants.v#L32), [ap_refl](Operational/Approximants.v#L72), [ap_mono](Operational/Approximants.v#L75), [ap_ren](Operational/Approximants.v#L80), [up_val](Operational/Approximants.v#L90), [up_typeV](Operational/Approximants.v#L92), [up_typeC](Operational/Approximants.v#L94), [ap_sub](Operational/Approximants.v#L97), [ap_beta](Operational/Approximants.v#L107), [ap_beta2](Operational/Approximants.v#L112), [ap_betaV](Operational/Approximants.v#L117), [ap_betaC](Operational/Approximants.v#L119), [match_step_fwd](Operational/Approximants.v#L138), [match_step_bwd](Operational/Approximants.v#L179), [match_path_fwd](Operational/Approximants.v#L201), [match_path_bwd](Operational/Approximants.v#L209), [final_fwd](Operational/Approximants.v#L222), [final_bwd](Operational/Approximants.v#L224), [composed](Operational/Approximants.v#L246), [map_limit](Operational/Approximants.v#L248), [subst_compatible](Operational/Approximants.v#L251), [contexts_compatible](Operational/Approximants.v#L259), [equality_chain_closed](Operational/Approximants.v#L268), [approximate_typed](Operational/Approximants.v#L294), [halting_boolean](Operational/Approximants.v#L302), [contextual_observations_exact](Operational/Approximants.v#L310), [contextual_chain_closed](Operational/Approximants.v#L326), [once_compatible](Operational/Approximants.v#L340), [twice_compatible](Operational/Approximants.v#L342), [closed_cycle](Operational/Approximants.v#L356), [bottom_probe](Operational/Approximants.v#L366), [loop_probe_typed](Operational/Approximants.v#L378).
- **Theorems** — [finite_fix](Operational/Approximants.v#L233), [binary_composition](Operational/Approximants.v#L274), [audit_relation_chain_closed](Operational/Approximants.v#L349), [audit_relation_bottom](Operational/Approximants.v#L387).
- **Corollaries** — [nonlinear_fix_test](Operational/Approximants.v#L283).
- **Explicit induction schemes** — [val_ap_ind'](Operational/Approximants.v#L68), [cctx_ind_ap](Operational/Approximants.v#L256).

## [Operational/ChurchDictionary.v](Operational/ChurchDictionary.v)

- **Definitions** — [converter](Operational/ChurchDictionary.v#L8), [dict](Operational/ChurchDictionary.v#L9), [provider](Operational/ChurchDictionary.v#L10), [interface](Operational/ChurchDictionary.v#L11), [roundtrip](Operational/ChurchDictionary.v#L16), [encoder](Operational/ChurchDictionary.v#L29), [decoder](Operational/ChurchDictionary.v#L31), [sealProvider](Operational/ChurchDictionary.v#L33), [observe_with](Operational/ChurchDictionary.v#L49), [observe](Operational/ChurchDictionary.v#L63), [wrapped](Operational/ChurchDictionary.v#L67), [privateProvider](Operational/ChurchDictionary.v#L84).
- **Lemmas** — [roundtrip_typed_true](Operational/ChurchDictionary.v#L22), [roundtrip_typed_false](Operational/ChurchDictionary.v#L24), [provider_typed](Operational/ChurchDictionary.v#L36), [observe_with_typed](Operational/ChurchDictionary.v#L52), [observe_typed](Operational/ChurchDictionary.v#L64), [observes_true](Operational/ChurchDictionary.v#L69), [observes_false](Operational/ChurchDictionary.v#L71), [privateProvider_typed](Operational/ChurchDictionary.v#L87).
- **Theorems** — [separates_roundtrips](Operational/ChurchDictionary.v#L74), [private_separation](Operational/ChurchDictionary.v#L101).

## [Pure/Church.v](Pure/Church.v)

- **Definitions** — [answer](Pure/Church.v#L9), [callback](Pure/Church.v#L10), [call](Pure/Church.v#L11), [shift_answer](Pure/Church.v#L59), [generic](Pure/Church.v#L60), [fill_answer](Pure/Church.v#L61), [fill_payload](Pure/Church.v#L62).
- **Inductive types and relations** — [neutral](Pure/Church.v#L12).
- **Lemmas** — [singleton_value](Pure/Church.v#L16), [variable_thunk](Pure/Church.v#L18), [variable_bool](Pure/Church.v#L24), [variable_prod](Pure/Church.v#L26), [shift_F](Pure/Church.v#L63), [generic_typed](Pure/Church.v#L65), [fill_generic](Pure/Church.v#L71), [fill_scoped](Pure/Church.v#L73).
- **Theorems** — [symbolic_progress](Pure/Church.v#L29), [answer_progress](Pure/Church.v#L52).

## [Pure/Contexts.v](Pure/Contexts.v)

- **Definitions** — [inspector](Pure/Contexts.v#L24).
- **Inductive types and relations** — [demand](Pure/Contexts.v#L34).
- **Lemmas** — [F_sub](Pure/Contexts.v#L12), [D_sub](Pure/Contexts.v#L14), [provider_sub](Pure/Contexts.v#L16), [inst_domain](Pure/Contexts.v#L21), [inspector_typed](Pure/Contexts.v#L25), [inspector_sub](Pure/Contexts.v#L27), [payload_closed](Pure/Contexts.v#L29), [inspector_unique](Pure/Contexts.v#L31), [active_stage](Pure/Contexts.v#L38), [round_argument_typed](Pure/Contexts.v#L51), [expose_round](Pure/Contexts.v#L60), [active_no_halt](Pure/Contexts.v#L67), [pure_heap](Pure/Contexts.v#L76), [terminal_agreement](Pure/Contexts.v#L81), [left_halt](Pure/Contexts.v#L93), [round_typed](Pure/Contexts.v#L116), [halt_in_context](Pure/Contexts.v#L119).
- **Theorems** — [source_contextual](Pure/Contexts.v#L127), [not_fully_abstract](Pure/Contexts.v#L135).

## [Pure/Dictionary.v](Pure/Dictionary.v)

- **Definitions** — [X](Pure/Dictionary.v#L12), [weakT](Pure/Dictionary.v#L13), [weakV](Pure/Dictionary.v#L14), [atB](Pure/Dictionary.v#L15), [ask](Pure/Dictionary.v#L16), [askX](Pure/Dictionary.v#L17), [bit](Pure/Dictionary.v#L70), [consume_fields](Pure/Dictionary.v#L71), [local_call](Pure/Dictionary.v#L74), [consume](Pure/Dictionary.v#L75), [decoder_body](Pure/Dictionary.v#L102).
- **Lemmas** — [generic_application](Pure/Dictionary.v#L19), [ask_specialized](Pure/Dictionary.v#L26), [type_instance](Pure/Dictionary.v#L28), [dict_instance](Pure/Dictionary.v#L30), [solver_typed](Pure/Dictionary.v#L37), [specialize_cequiv](Pure/Dictionary.v#L41), [ret_specialized](Pure/Dictionary.v#L47), [cequiv_obs](Pure/Dictionary.v#L54), [call_fund](Pure/Dictionary.v#L61), [dict_PL](Pure/Dictionary.v#L76), [fields_typed](Pure/Dictionary.v#L78), [consume_typed](Pure/Dictionary.v#L86), [halts_suffix](Pure/Dictionary.v#L88), [ret_steps](Pure/Dictionary.v#L94), [beta_force](Pure/Dictionary.v#L100), [feed_pair](Pure/Dictionary.v#L104), [feed_value](Pure/Dictionary.v#L110), [atB_typed](Pure/Dictionary.v#L118), [decoder_body_typed](Pure/Dictionary.v#L122), [decoder_cannot_halt](Pure/Dictionary.v#L127).
- **Theorems** — [no_source_roundtrip](Pure/Dictionary.v#L139).

## [Pure/Errors.v](Pure/Errors.v)

- **Definitions** — [compatible](Pure/Errors.v#L29).
- **Recursive definitions** — [forgetV](Pure/Errors.v#L9), [forgetC](Pure/Errors.v#L14), [vc_focus](Pure/Errors.v#L76).
- **Lemmas** — [forget_ren](Pure/Errors.v#L25), [comp_vl](Pure/Errors.v#L30), [comp_vty](Pure/Errors.v#L32), [comp_cty](Pure/Errors.v#L34), [forget_sub](Pure/Errors.v#L36), [forget_vsub](Pure/Errors.v#L40), [forget_vsub2](Pure/Errors.v#L42), [forget_tsubV](Pure/Errors.v#L44), [forget_tsubC](Pure/Errors.v#L46), [forget_step](Pure/Errors.v#L48), [forget_ready](Pure/Errors.v#L52), [forget_steps](Pure/Errors.v#L58), [recover_steps](Pure/Errors.v#L60), [same_errors](Pure/Errors.v#L69), [forget_context](Pure/Errors.v#L78).
- **Theorems** — [error_in_context](Pure/Errors.v#L82).
- **Explicit induction schemes** — [cc_focus](Pure/Errors.v#L76).

## [Pure/Factor.v](Pure/Factor.v)

- **Definitions** — [fallback](Pure/Factor.v#L23), [reify](Pure/Factor.v#L24), [totalC](Pure/Factor.v#L30), [callbackPER](Pure/Factor.v#L34).
- **Lemmas** — [sub_one](Pure/Factor.v#L10), [sub_two](Pure/Factor.v#L12), [ustep_substitute](Pure/Factor.v#L15), [usteps_substitute](Pure/Factor.v#L20), [reify_typed](Pure/Factor.v#L25), [wf_totalC](Pure/Factor.v#L31), [payload_parametric](Pure/Factor.v#L35), [fallback_dom](Pure/Factor.v#L47), [closed_ren_sub](Pure/Factor.v#L52), [generic_erased](Pure/Factor.v#L54), [reify_erased](Pure/Factor.v#L56), [returned_erasure](Pure/Factor.v#L61), [ret_erasure](Pure/Factor.v#L66), [call_dom](Pure/Factor.v#L74), [payload_dom](Pure/Factor.v#L84), [steps_typed_open](Pure/Factor.v#L88).
- **Theorems** — [returned_factor](Pure/Factor.v#L91).

## [Pure/Return.v](Pure/Return.v)

- **Definitions** — [fill_with](Pure/Return.v#L11).
- **Lemmas** — [fill_with_generic](Pure/Return.v#L12), [fill_step](Pure/Return.v#L15), [callback_prefix](Pure/Return.v#L20).
- **Theorems** — [halt_comes_from_callback](Pure/Return.v#L42), [halt_after_type_substitution](Pure/Return.v#L67).
- **Corollaries** — [bind_halts](Pure/Return.v#L52), [no_abstract_result](Pure/Return.v#L74).

## [ScriptReplay/CaseTypes.v](ScriptReplay/CaseTypes.v)

- **Definitions** — [dynV](ScriptReplay/CaseTypes.v#L9), [handleG](ScriptReplay/CaseTypes.v#L16).
- **Recursive definitions** — [handleV](ScriptReplay/CaseTypes.v#L10), [handleC](ScriptReplay/CaseTypes.v#L13).
- **Lemmas** — [opt_ren](ScriptReplay/CaseTypes.v#L17), [opt_sub](ScriptReplay/CaseTypes.v#L19), [kv_ren](ScriptReplay/CaseTypes.v#L21), [kv_sub](ScriptReplay/CaseTypes.v#L23), [handle_ren](ScriptReplay/CaseTypes.v#L25), [handle_sub](ScriptReplay/CaseTypes.v#L29), [hvinst](ScriptReplay/CaseTypes.v#L40), [hcinst](ScriptReplay/CaseTypes.v#L42), [VG](ScriptReplay/CaseTypes.v#L44), [CG](ScriptReplay/CaseTypes.v#L46), [source_types](ScriptReplay/CaseTypes.v#L48), [source_env](ScriptReplay/CaseTypes.v#L50).

## [ScriptReplay/CompilerParameters.v](ScriptReplay/CompilerParameters.v)

- **Definitions** — [opt](ScriptReplay/CompilerParameters.v#L8), [kv](ScriptReplay/CompilerParameters.v#L9), [gen](ScriptReplay/CompilerParameters.v#L10), [actual](ScriptReplay/CompilerParameters.v#L11), [local_generator](ScriptReplay/CompilerParameters.v#L14), [call3](ScriptReplay/CompilerParameters.v#L15), [empty](ScriptReplay/CompilerParameters.v#L18).
- **Lemmas** — [actual_typed](ScriptReplay/CompilerParameters.v#L12), [local_pure](ScriptReplay/CompilerParameters.v#L16).

## [ScriptReplay/ControlOps.v](ScriptReplay/ControlOps.v)

- **Definitions** — [escape](ScriptReplay/ControlOps.v#L12), [advance](ScriptReplay/ControlOps.v#L41), [select](ScriptReplay/ControlOps.v#L42), [observes](ScriptReplay/ControlOps.v#L69), [outcome](ScriptReplay/ControlOps.v#L70).
- **Recursive definitions** — [plug](ScriptReplay/ControlOps.v#L9).
- **Inductive types and relations** — [transfer](ScriptReplay/ControlOps.v#L15), [choose](ScriptReplay/ControlOps.v#L43), [execution](ScriptReplay/ControlOps.v#L64).
- **Lemmas** — [transfer_deterministic](ScriptReplay/ControlOps.v#L20), [transfer_excludes_pure](ScriptReplay/ControlOps.v#L23), [terminal_no_transfer](ScriptReplay/ControlOps.v#L30), [transfer_plug](ScriptReplay/ControlOps.v#L33), [transfer_at](ScriptReplay/ControlOps.v#L36), [choose_deterministic](ScriptReplay/ControlOps.v#L47), [choose_excludes_pure](ScriptReplay/ControlOps.v#L49), [choose_excludes_transfer](ScriptReplay/ControlOps.v#L55), [terminal_no_choice](ScriptReplay/ControlOps.v#L57), [choice_plug](ScriptReplay/ControlOps.v#L59), [choice_at](ScriptReplay/ControlOps.v#L61), [pure_prefix](ScriptReplay/ControlOps.v#L72), [pure_prefixes](ScriptReplay/ControlOps.v#L82), [jump_prefix](ScriptReplay/ControlOps.v#L84), [choose_prefix](ScriptReplay/ControlOps.v#L94), [no_divergent_outcome](ScriptReplay/ControlOps.v#L104), [outcome_unique](ScriptReplay/ControlOps.v#L112), [subst_plug](ScriptReplay/ControlOps.v#L121), [escape_beta](ScriptReplay/ControlOps.v#L124).

## [ScriptReplay/ControlTyped.v](ScriptReplay/ControlTyped.v)

- **Definitions** — [escapeTy](ScriptReplay/ControlTyped.v#L8), [consumerTy](ScriptReplay/ControlTyped.v#L9), [controlTy](ScriptReplay/ControlTyped.v#L10), [resume](ScriptReplay/ControlTyped.v#L12), [capture](ScriptReplay/ControlTyped.v#L52), [control](ScriptReplay/ControlTyped.v#L53).
- **Lemmas** — [resume_obs](ScriptReplay/ControlTyped.v#L13), [resumed_in_domain](ScriptReplay/ControlTyped.v#L21), [resumed_related](ScriptReplay/ControlTyped.v#L27), [escape_related](ScriptReplay/ControlTyped.v#L36), [escape_in_domain](ScriptReplay/ControlTyped.v#L44), [capture_obs](ScriptReplay/ControlTyped.v#L55), [capture_in_domain](ScriptReplay/ControlTyped.v#L64), [control_typed](ScriptReplay/ControlTyped.v#L82), [empty_stack](ScriptReplay/ControlTyped.v#L95).

## [ScriptReplay/Dictionary.v](ScriptReplay/Dictionary.v)

- **Definitions** — [X](ScriptReplay/Dictionary.v#L7), [Z](ScriptReplay/Dictionary.v#L8), [option_of](ScriptReplay/Dictionary.v#L9), [dictionary](ScriptReplay/Dictionary.v#L11), [allocate](ScriptReplay/Dictionary.v#L12).

## [ScriptReplay/Effects.v](ScriptReplay/Effects.v)

- **Definitions** — [chooseTy](ScriptReplay/Effects.v#L10), [chooser](ScriptReplay/Effects.v#L11), [choice](ScriptReplay/Effects.v#L12), [pick](ScriptReplay/Effects.v#L46), [blank](ScriptReplay/Effects.v#L48), [effects](ScriptReplay/Effects.v#L49), [call](ScriptReplay/Effects.v#L59), [call2](ScriptReplay/Effects.v#L60).
- **Lemmas** — [observed_choice](ScriptReplay/Effects.v#L14), [choose_in_domain](ScriptReplay/Effects.v#L26), [choice_typed](ScriptReplay/Effects.v#L33), [effects_typed](ScriptReplay/Effects.v#L50), [subst_escape](ScriptReplay/Effects.v#L54).

## [ScriptReplay/Emission.v](ScriptReplay/Emission.v)

- **Definitions** — [realizes](ScriptReplay/Emission.v#L39).
- **Recursive definitions** — [emitV](ScriptReplay/Emission.v#L10), [emitC](ScriptReplay/Emission.v#L15).
- **Lemmas** — [emits](ScriptReplay/Emission.v#L24), [source_emission](ScriptReplay/Emission.v#L31), [emits_ren](ScriptReplay/Emission.v#L35), [realizes_up](ScriptReplay/Emission.v#L40), [realizes_V](ScriptReplay/Emission.v#L42), [realizes_C](ScriptReplay/Emission.v#L44), [emits_sub](ScriptReplay/Emission.v#L46).

## [ScriptReplay/Encoding.v](ScriptReplay/Encoding.v)

- **Definitions** — [up2](ScriptReplay/Encoding.v#L11), [up3](ScriptReplay/Encoding.v#L12), [packet](ScriptReplay/Encoding.v#L13), [body](ScriptReplay/Encoding.v#L14), [inspect](ScriptReplay/Encoding.v#L16), [request](ScriptReplay/Encoding.v#L17), [fresh](ScriptReplay/Encoding.v#L18), [closedV](ScriptReplay/Encoding.v#L38), [closedC](ScriptReplay/Encoding.v#L39), [stable](ScriptReplay/Encoding.v#L40), [extension](ScriptReplay/Encoding.v#L41), [substV](ScriptReplay/Encoding.v#L42), [coherent](ScriptReplay/Encoding.v#L108), [fixes](ScriptReplay/Encoding.v#L147).
- **Recursive definitions** — [cr_ind'](ScriptReplay/Encoding.v#L67), [scopedV](ScriptReplay/Encoding.v#L134), [scopedC](ScriptReplay/Encoding.v#L137).
- **Inductive types and relations** — [vr](ScriptReplay/Encoding.v#L44), [cr](ScriptReplay/Encoding.v#L52).
- **Lemmas** — [pair_packet](ScriptReplay/Encoding.v#L20), [extract_decoder](ScriptReplay/Encoding.v#L28), [grow](ScriptReplay/Encoding.v#L69), [closed_as_ren](ScriptReplay/Encoding.v#L72), [actual_closed](ScriptReplay/Encoding.v#L74), [packet_ren](ScriptReplay/Encoding.v#L76), [packet_sub](ScriptReplay/Encoding.v#L78), [rename_3](ScriptReplay/Encoding.v#L80), [substitute_3](ScriptReplay/Encoding.v#L82), [request_ren](ScriptReplay/Encoding.v#L84), [request_sub](ScriptReplay/Encoding.v#L89), [fresh_ren](ScriptReplay/Encoding.v#L95), [fresh_sub](ScriptReplay/Encoding.v#L97), [renamed](ScriptReplay/Encoding.v#L101), [term_lift](ScriptReplay/Encoding.v#L109), [type_lift_v](ScriptReplay/Encoding.v#L111), [type_lift_c](ScriptReplay/Encoding.v#L113), [substituted](ScriptReplay/Encoding.v#L115), [one](ScriptReplay/Encoding.v#L123), [two](ScriptReplay/Encoding.v#L125), [type1](ScriptReplay/Encoding.v#L127), [type2](ScriptReplay/Encoding.v#L129), [typed_support](ScriptReplay/Encoding.v#L143), [fixes_up](ScriptReplay/Encoding.v#L148), [support](ScriptReplay/Encoding.v#L150), [closed_value](ScriptReplay/Encoding.v#L159), [closed_comp](ScriptReplay/Encoding.v#L161).
- **Explicit induction schemes** — [vr_ind'](ScriptReplay/Encoding.v#L67).

## [ScriptReplay/Erase.v](ScriptReplay/Erase.v)

- **Definitions** — [varsub](ScriptReplay/Erase.v#L112).
- **Recursive definitions** — [erv](ScriptReplay/Erase.v#L12), [erc](ScriptReplay/Erase.v#L21), [cm_ind_e](ScriptReplay/Erase.v#L38), [ntappV](ScriptReplay/Erase.v#L92), [ntappC](ScriptReplay/Erase.v#L99).
- **Inductive types and relations** — [ustepsn](ScriptReplay/Erase.v#L221).
- **Lemmas** — [erase_ren](ScriptReplay/Erase.v#L41), [erv_up](ScriptReplay/Erase.v#L50), [erv_upV](ScriptReplay/Erase.v#L56), [erv_upC](ScriptReplay/Erase.v#L59), [erase_subst_gen](ScriptReplay/Erase.v#L62), [erase_subst](ScriptReplay/Erase.v#L70), [erase_vsubst1](ScriptReplay/Erase.v#L77), [erase_vsubst2](ScriptReplay/Erase.v#L80), [erase_tsubstV](ScriptReplay/Erase.v#L83), [erase_tsubstC](ScriptReplay/Erase.v#L86), [varsub_up](ScriptReplay/Erase.v#L114), [varsub_upV](ScriptReplay/Erase.v#L120), [varsub_upC](ScriptReplay/Erase.v#L123), [ntapp_subst](ScriptReplay/Erase.v#L126), [ntapp_tsubst](ScriptReplay/Erase.v#L139), [erase_sim](ScriptReplay/Erase.v#L147), [steps_trans](ScriptReplay/Erase.v#L180), [usteps_one](ScriptReplay/Erase.v#L184), [erase_steps](ScriptReplay/Erase.v#L187), [erase_progress](ScriptReplay/Erase.v#L205), [usteps_n](ScriptReplay/Erase.v#L225), [ustepsn_prefix](ScriptReplay/Erase.v#L229), [ustepsn_usteps](ScriptReplay/Erase.v#L240), [erase_div_aux](ScriptReplay/Erase.v#L243).
- **Theorems** — [erase_halts](ScriptReplay/Erase.v#L198), [erase_errs](ScriptReplay/Erase.v#L201), [erase_diverges](ScriptReplay/Erase.v#L267).
- **Explicit induction schemes** — [vl_ind_e](ScriptReplay/Erase.v#L37).

## [ScriptReplay/Exposure.v](ScriptReplay/Exposure.v)

- **Definitions** — [boundary](ScriptReplay/Exposure.v#L25), [exposed](ScriptReplay/Exposure.v#L29).
- **Inductive types and relations** — [silent_path](ScriptReplay/Exposure.v#L15).
- **Lemmas** — [prefix_silent](ScriptReplay/Exposure.v#L19), [reached_by_step](ScriptReplay/Exposure.v#L32), [ordinary_quiet](ScriptReplay/Exposure.v#L41), [physical_observation](ScriptReplay/Exposure.v#L47), [ready_or_terminal](ScriptReplay/Exposure.v#L51), [end_shape](ScriptReplay/Exposure.v#L66), [end_reached](ScriptReplay/Exposure.v#L71), [decrement](ScriptReplay/Exposure.v#L73), [expose_fuel](ScriptReplay/Exposure.v#L83).
- **Theorems** — [expose](ScriptReplay/Exposure.v#L106).

## [ScriptReplay/Focus.v](ScriptReplay/Focus.v)

- **Definitions** — [improves](ScriptReplay/Focus.v#L16).
- **Recursive definitions** — [view](ScriptReplay/Focus.v#L11).
- **Inductive types and relations** — [action](ScriptReplay/Focus.v#L10).
- **Lemmas** — [silent](ScriptReplay/Focus.v#L21), [plug_join](ScriptReplay/Focus.v#L43), [lift_app](ScriptReplay/Focus.v#L45), [allocation](ScriptReplay/Focus.v#L48), [opening](ScriptReplay/Focus.v#L63), [closed_parts](ScriptReplay/Focus.v#L85), [closed_client](ScriptReplay/Focus.v#L92).

## [ScriptReplay/Fundamental.v](ScriptReplay/Fundamental.v)

- **Definitions** — [Grel](ScriptReplay/Fundamental.v#L15).
- **Lemmas** — [fixN_step](ScriptReplay/Fundamental.v#L10), [Grel_cons](ScriptReplay/Fundamental.v#L19), [Grel_diagL](ScriptReplay/Fundamental.v#L24), [Grel_diagR](ScriptReplay/Fundamental.v#L30), [Grel_shiftV](ScriptReplay/Fundamental.v#L36), [Grel_shiftC](ScriptReplay/Fundamental.v#L45), [usubst1_up](ScriptReplay/Fundamental.v#L55), [usubst2_up](ScriptReplay/Fundamental.v#L61), [ustep1](ScriptReplay/Fundamental.v#L70), [rc_expand](ScriptReplay/Fundamental.v#L74), [rc_expand1](ScriptReplay/Fundamental.v#L82), [diag_domV](ScriptReplay/Fundamental.v#L87), [diag_domC](ScriptReplay/Fundamental.v#L89).
- **Theorems** — [fundamental](ScriptReplay/Fundamental.v#L92).
- **Corollaries** — [fundamental_closed](ScriptReplay/Fundamental.v#L195).

## [ScriptReplay/LiteralTransfer.v](ScriptReplay/LiteralTransfer.v)

- **Definitions** — [observation_code](ScriptReplay/LiteralTransfer.v#L81).
- **Recursive definitions** — [contextC](ScriptReplay/LiteralTransfer.v#L14), [contextV](ScriptReplay/LiteralTransfer.v#L35).
- **Lemmas** — [interpret_plug](ScriptReplay/LiteralTransfer.v#L44), [contexts](ScriptReplay/LiteralTransfer.v#L51), [model_pair](ScriptReplay/LiteralTransfer.v#L70), [valid_observation](ScriptReplay/LiteralTransfer.v#L83), [ground_tests](ScriptReplay/LiteralTransfer.v#L85).

## [ScriptReplay/LogicModel.v](ScriptReplay/LogicModel.v)

- **Definitions** — [lsk_eq_dec](ScriptReplay/LogicModel.v#L19), [cast](ScriptReplay/LogicModel.v#L31), [senv](ScriptReplay/LogicModel.v#L34), [sorts](ScriptReplay/LogicModel.v#L35), [dcons](ScriptReplay/LogicModel.v#L36), [restrict](ScriptReplay/LogicModel.v#L70), [holds](ScriptReplay/LogicModel.v#L106), [erel](ScriptReplay/LogicModel.v#L231), [Dwf](ScriptReplay/LogicModel.v#L297), [serel](ScriptReplay/LogicModel.v#L435), [GrelP](ScriptReplay/LogicModel.v#L536), [DrelP](ScriptReplay/LogicModel.v#L539), [ragree](ScriptReplay/LogicModel.v#L692), [restrictV](ScriptReplay/LogicModel.v#L764), [srenv](ScriptReplay/LogicModel.v#L767), [AgV](ScriptReplay/LogicModel.v#L941), [AgC](ScriptReplay/LogicModel.v#L946), [hatT](ScriptReplay/LogicModel.v#L1166), [thunkR](ScriptReplay/LogicModel.v#L1177).
- **Recursive definitions** — [sk](ScriptReplay/LogicModel.v#L22), [lsem](ScriptReplay/LogicModel.v#L25), [dflt](ScriptReplay/LogicModel.v#L28), [skof](ScriptReplay/LogicModel.v#L39), [resp](ScriptReplay/LogicModel.v#L50), [lperS](ScriptReplay/LogicModel.v#L58), [den](ScriptReplay/LogicModel.v#L74).
- **Inductive types and relations** — [lsk](ScriptReplay/LogicModel.v#L17).
- **Lemmas** — [cast_id](ScriptReplay/LogicModel.v#L110), [cast_neq](ScriptReplay/LogicModel.v#L116), [resp_sym](ScriptReplay/LogicModel.v#L119), [resp_trans](ScriptReplay/LogicModel.v#L127), [resp_refl_l](ScriptReplay/LogicModel.v#L136), [resp_refl_r](ScriptReplay/LogicModel.v#L138), [dflt_resp](ScriptReplay/LogicModel.v#L141), [resp_cast](ScriptReplay/LogicModel.v#L144), [cast_arrV](ScriptReplay/LogicModel.v#L150), [cast_arrL](ScriptReplay/LogicModel.v#L158), [sk_ren](ScriptReplay/LogicModel.v#L168), [sk_subst](ScriptReplay/LogicModel.v#L171), [skof_ext](ScriptReplay/LogicModel.v#L174), [skof_ren](ScriptReplay/LogicModel.v#L184), [skof_subst](ScriptReplay/LogicModel.v#L193), [closedR_iff](ScriptReplay/LogicModel.v#L206), [restrict_iff](ScriptReplay/LogicModel.v#L215), [lperS_ren](ScriptReplay/LogicModel.v#L219), [val_ren](ScriptReplay/LogicModel.v#L234), [peq_upV](ScriptReplay/LogicModel.v#L240), [peq_upC](ScriptReplay/LogicModel.v#L242), [tPV_ren](ScriptReplay/LogicModel.v#L245), [tPC_ren](ScriptReplay/LogicModel.v#L248), [den_ren](ScriptReplay/LogicModel.v#L252), [Dwf_erel](ScriptReplay/LogicModel.v#L299), [Dwf_dcons](ScriptReplay/LogicModel.v#L302), [den_cong](ScriptReplay/LogicModel.v#L305), [den_W](ScriptReplay/LogicModel.v#L313), [cast_dflt](ScriptReplay/LogicModel.v#L316), [to_dflt](ScriptReplay/LogicModel.v#L319), [resp_dflt_neq](ScriptReplay/LogicModel.v#L324), [den_kind](ScriptReplay/LogicModel.v#L328), [sem_substP_V](ScriptReplay/LogicModel.v#L383), [sem_substP_C](ScriptReplay/LogicModel.v#L385), [tPV_subst](ScriptReplay/LogicModel.v#L388), [tPC_subst](ScriptReplay/LogicModel.v#L391), [lperS_subst](ScriptReplay/LogicModel.v#L395), [val_subst](ScriptReplay/LogicModel.v#L403), [peq_subst_id](ScriptReplay/LogicModel.v#L410), [peq_subst_upV](ScriptReplay/LogicModel.v#L416), [peq_subst_upC](ScriptReplay/LogicModel.v#L425), [serel_ren](ScriptReplay/LogicModel.v#L438), [den_subst](ScriptReplay/LogicModel.v#L450), [GrelP_Grel](ScriptReplay/LogicModel.v#L543), [fund_val](ScriptReplay/LogicModel.v#L549), [fund_comp](ScriptReplay/LogicModel.v#L553), [per_iffV](ScriptReplay/LogicModel.v#L557), [thunk_dom](ScriptReplay/LogicModel.v#L564), [skof_typed](ScriptReplay/LogicModel.v#L567), [DrelP_sorts](ScriptReplay/LogicModel.v#L578), [GrelP_cons](ScriptReplay/LogicModel.v#L582), [DrelP_cons](ScriptReplay/LogicModel.v#L585), [GrelP_shiftV](ScriptReplay/LogicModel.v#L589), [GrelP_shiftC](ScriptReplay/LogicModel.v#L595), [DrelP_shiftV](ScriptReplay/LogicModel.v#L602), [DrelP_shiftC](ScriptReplay/LogicModel.v#L609), [holds_lift](ScriptReplay/LogicModel.v#L648), [holds_lift_v](ScriptReplay/LogicModel.v#L654), [holds_PAnd](ScriptReplay/LogicModel.v#L659), [holds_PIff](ScriptReplay/LogicModel.v#L672), [holds_PFalse](ScriptReplay/LogicModel.v#L675), [holds_PExV](ScriptReplay/LogicModel.v#L678), [ragree_V](ScriptReplay/LogicModel.v#L697), [ragree_C](ScriptReplay/LogicModel.v#L706), [allV_dom](ScriptReplay/LogicModel.v#L715), [allC_dom](ScriptReplay/LogicModel.v#L720), [dom_irr](ScriptReplay/LogicModel.v#L726), [vsat_iff](ScriptReplay/LogicModel.v#L773), [csat_iff](ScriptReplay/LogicModel.v#L781), [wf_req](ScriptReplay/LogicModel.v#L789), [rc_reduce](ScriptReplay/LogicModel.v#L797), [restrictV_iff](ScriptReplay/LogicModel.v#L806), [srenv_envV](ScriptReplay/LogicModel.v#L810), [srenv_extV](ScriptReplay/LogicModel.v#L822), [srenv_extC](ScriptReplay/LogicModel.v#L841), [srenv_eqEnv](ScriptReplay/LogicModel.v#L861), [restrictV_vsat](ScriptReplay/LogicModel.v#L873), [restrict_csat](ScriptReplay/LogicModel.v#L883), [restrictV_resp](ScriptReplay/LogicModel.v#L893), [restrict_resp](ScriptReplay/LogicModel.v#L903), [restrict_closed](ScriptReplay/LogicModel.v#L913), [ragree_restrictV](ScriptReplay/LogicModel.v#L919), [ragree_restrict](ScriptReplay/LogicModel.v#L926), [force_step](ScriptReplay/LogicModel.v#L933), [app_force_step](ScriptReplay/LogicModel.v#L936), [ag_var](ScriptReplay/LogicModel.v#L951), [ag_bool](ScriptReplay/LogicModel.v#L954), [ag_case](ScriptReplay/LogicModel.v#L957), [ag_osum](ScriptReplay/LogicModel.v#L960), [ag_U](ScriptReplay/LogicModel.v#L963), [ag_cvar](ScriptReplay/LogicModel.v#L972), [ag_obs](ScriptReplay/LogicModel.v#L975), [ag_comp](ScriptReplay/LogicModel.v#L982), [ag_prod](ScriptReplay/LogicModel.v#L994), [fold_scons](ScriptReplay/LogicModel.v#L1044), [ag_compV](ScriptReplay/LogicModel.v#L1048), [ag_compC](ScriptReplay/LogicModel.v#L1059), [ag_arr](ScriptReplay/LogicModel.v#L1070), [ragree_rV](ScriptReplay/LogicModel.v#L1105), [ragree_rC](ScriptReplay/LogicModel.v#L1113), [ag_allV](ScriptReplay/LogicModel.v#L1121), [holds_CompRel0](ScriptReplay/LogicModel.v#L1168), [hatT_thunkR](ScriptReplay/LogicModel.v#L1179), [ag_allC](ScriptReplay/LogicModel.v#L1185).
- **Theorems** — [den_lper](ScriptReplay/LogicModel.v#L617), [agree](ScriptReplay/LogicModel.v#L1247).
- **Abbreviations** — [K2](ScriptReplay/LogicModel.v#L762).

## [ScriptReplay/Model.v](ScriptReplay/Model.v)

- **Definitions** — [vrel](ScriptReplay/Model.v#L17), [vrel_iff](ScriptReplay/Model.v#L19), [crel_iff](ScriptReplay/Model.v#L20), [vconv](ScriptReplay/Model.v#L22), [Lift](ScriptReplay/Model.v#L26), [vdom](ScriptReplay/Model.v#L84), [cTT](ScriptReplay/Model.v#L100), [vsat](ScriptReplay/Model.v#L110), [csat](ScriptReplay/Model.v#L112), [diag](ScriptReplay/Model.v#L170), [rconv](ScriptReplay/Model.v#L172), [peq](ScriptReplay/Model.v#L175), [req](ScriptReplay/Model.v#L177), [wf](ScriptReplay/Model.v#L181), [pconsV](ScriptReplay/Model.v#L186), [pconsC](ScriptReplay/Model.v#L187), [rconsV](ScriptReplay/Model.v#L188), [rconsC](ScriptReplay/Model.v#L190), [tvarV](ScriptReplay/Model.v#L220), [tvarC](ScriptReplay/Model.v#L229), [bool_rel](ScriptReplay/Model.v#L239), [boolPER](ScriptReplay/Model.v#L241), [tboolT](ScriptReplay/Model.v#L249), [obs_rel](ScriptReplay/Model.v#L347), [obsC](ScriptReplay/Model.v#L354), [tobsT](ScriptReplay/Model.v#L356), [uR](ScriptReplay/Model.v#L368), [UPER](ScriptReplay/Model.v#L370), [tU](ScriptReplay/Model.v#L381), [pR](ScriptReplay/Model.v#L397), [prodPER](ScriptReplay/Model.v#L406), [tprod](ScriptReplay/Model.v#L415), [arrR](ScriptReplay/Model.v#L432), [arrC](ScriptReplay/Model.v#L443), [tarr](ScriptReplay/Model.v#L452), [allVR](ScriptReplay/Model.v#L476), [allVC](ScriptReplay/Model.v#L479), [tallV](ScriptReplay/Model.v#L500), [allCR](ScriptReplay/Model.v#L537), [allCC](ScriptReplay/Model.v#L540), [tallC](ScriptReplay/Model.v#L563).
- **Recursive definitions** — [semV](ScriptReplay/Model.v#L603), [semC](ScriptReplay/Model.v#L611).
- **Records** — [VPER](ScriptReplay/Model.v#L72), [CPER](ScriptReplay/Model.v#L78), [penv](ScriptReplay/Model.v#L165), [renv](ScriptReplay/Model.v#L168), [RTyV](ScriptReplay/Model.v#L197), [RTyC](ScriptReplay/Model.v#L206).
- **Lemmas** — [Lift_mono](ScriptReplay/Model.v#L30), [Lift_iff](ScriptReplay/Model.v#L36), [Lift_conv](ScriptReplay/Model.v#L39), [Lift_comp](ScriptReplay/Model.v#L48), [Lift_err](ScriptReplay/Model.v#L67), [vdom_l](ScriptReplay/Model.v#L86), [vdom_r](ScriptReplay/Model.v#L88), [Lift_sym](ScriptReplay/Model.v#L92), [Lift_trans](ScriptReplay/Model.v#L95), [vsat_per](ScriptReplay/Model.v#L115), [csat_per](ScriptReplay/Model.v#L117), [closedR_per](ScriptReplay/Model.v#L121), [csat_TTr](ScriptReplay/Model.v#L128), [closedR_TTr](ScriptReplay/Model.v#L131), [per_expand](ScriptReplay/Model.v#L135), [per_err](ScriptReplay/Model.v#L138), [per_fix0](ScriptReplay/Model.v#L141), [per_fix_approx](ScriptReplay/Model.v#L144), [cdom_l](ScriptReplay/Model.v#L147), [cdom_r](ScriptReplay/Model.v#L149), [TTr_iff](ScriptReplay/Model.v#L152), [vrel_iff_refl](ScriptReplay/Model.v#L215), [crel_iff_refl](ScriptReplay/Model.v#L217), [diag_eq](ScriptReplay/Model.v#L260), [tPV_ext](ScriptReplay/Model.v#L263), [tPC_ext](ScriptReplay/Model.v#L268), [peq_refl](ScriptReplay/Model.v#L273), [req_sym](ScriptReplay/Model.v#L276), [req_trans](ScriptReplay/Model.v#L282), [rconsV_eq](ScriptReplay/Model.v#L293), [rconsC_eq](ScriptReplay/Model.v#L299), [rconsV_conv](ScriptReplay/Model.v#L305), [rconsC_conv](ScriptReplay/Model.v#L307), [rconsV_diag](ScriptReplay/Model.v#L310), [rconsC_diag](ScriptReplay/Model.v#L312), [diag_conv](ScriptReplay/Model.v#L315), [vsat_conv](ScriptReplay/Model.v#L318), [csat_conv](ScriptReplay/Model.v#L325), [closedR_conv](ScriptReplay/Model.v#L332), [wf_diag](ScriptReplay/Model.v#L335), [wf_rconsV](ScriptReplay/Model.v#L338), [wf_rconsC](ScriptReplay/Model.v#L341), [obs_sym](ScriptReplay/Model.v#L349), [obs_trans](ScriptReplay/Model.v#L351), [uR_iff](ScriptReplay/Model.v#L378), [pR_iff](ScriptReplay/Model.v#L400), [arrR_iff](ScriptReplay/Model.v#L435).

## [ScriptReplay/Protocol.v](ScriptReplay/Protocol.v)

- **Definitions** — [void](ScriptReplay/Protocol.v#L11), [answer](ScriptReplay/Protocol.v#L12), [guard](ScriptReplay/Protocol.v#L13), [force_at](ScriptReplay/Protocol.v#L14), [check_label](ScriptReplay/Protocol.v#L15), [zero](ScriptReplay/Protocol.v#L27), [successor](ScriptReplay/Protocol.v#L29), [scan](ScriptReplay/Protocol.v#L32), [create_bits](ScriptReplay/Protocol.v#L35), [send_bits](ScriptReplay/Protocol.v#L36), [receive_bits](ScriptReplay/Protocol.v#L37).
- **Recursive definitions** — [prefix](ScriptReplay/Protocol.v#L17).
- **Lemmas** — [scan_typed](ScriptReplay/Protocol.v#L38), [zero_typed](ScriptReplay/Protocol.v#L40), [successor_typed](ScriptReplay/Protocol.v#L42).

## [ScriptReplay/RawTerms.v](ScriptReplay/RawTerms.v)

- **Definitions** — [rawC](ScriptReplay/RawTerms.v#L11), [rawV](ScriptReplay/RawTerms.v#L13), [fixed_env](ScriptReplay/RawTerms.v#L181).
- **Lemmas** — [rawC_dom](ScriptReplay/RawTerms.v#L16), [rawV_dom](ScriptReplay/RawTerms.v#L25), [c_force](ScriptReplay/RawTerms.v#L36), [c_lam](ScriptReplay/RawTerms.v#L46), [c_app](ScriptReplay/RawTerms.v#L55), [c_tlamV](ScriptReplay/RawTerms.v#L61), [c_tappV](ScriptReplay/RawTerms.v#L64), [c_tlamC](ScriptReplay/RawTerms.v#L70), [c_tappC](ScriptReplay/RawTerms.v#L73), [c_recB](ScriptReplay/RawTerms.v#L79), [c_recProd](ScriptReplay/RawTerms.v#L90), [c_halt](ScriptReplay/RawTerms.v#L105), [c_fix](ScriptReplay/RawTerms.v#L115), [v_pair](ScriptReplay/RawTerms.v#L141), [v_thunk](ScriptReplay/RawTerms.v#L147), [raw_var](ScriptReplay/RawTerms.v#L151), [raw_true](ScriptReplay/RawTerms.v#L153), [raw_false](ScriptReplay/RawTerms.v#L155), [raw_err](ScriptReplay/RawTerms.v#L157), [raw_rename](ScriptReplay/RawTerms.v#L159), [raw_value_rename](ScriptReplay/RawTerms.v#L167), [raw_weaken](ScriptReplay/RawTerms.v#L175), [ground_env](ScriptReplay/RawTerms.v#L182), [closed_generator](ScriptReplay/RawTerms.v#L184).

## [ScriptReplay/Reading.v](ScriptReplay/Reading.v)

- **Definitions** — [val_at](ScriptReplay/Reading.v#L9), [cmd_at](ScriptReplay/Reading.v#L10), [check](ScriptReplay/Reading.v#L11), [delta](ScriptReplay/Reading.v#L12), [ubind](ScriptReplay/Reading.v#L58), [wire](ScriptReplay/Reading.v#L67), [extend_scan](ScriptReplay/Reading.v#L108), [scan_k](ScriptReplay/Reading.v#L116).
- **Recursive definitions** — [label](ScriptReplay/Reading.v#L68).
- **Lemmas** — [inst_body](ScriptReplay/Reading.v#L13), [checked_pure](ScriptReplay/Reading.v#L15), [pure_star](ScriptReplay/Reading.v#L17), [delta_reject](ScriptReplay/Reading.v#L19), [test_choice](ScriptReplay/Reading.v#L29), [checked_prefix](ScriptReplay/Reading.v#L38), [rejects_bit](ScriptReplay/Reading.v#L44), [rejects_end](ScriptReplay/Reading.v#L49), [app_lam](ScriptReplay/Reading.v#L52), [force_lam](ScriptReplay/Reading.v#L55), [ret_reads](ScriptReplay/Reading.v#L59), [zero_label](ScriptReplay/Reading.v#L72), [next_label](ScriptReplay/Reading.v#L75), [label_zero](ScriptReplay/Reading.v#L78), [label_next](ScriptReplay/Reading.v#L85), [label_accept](ScriptReplay/Reading.v#L92), [label_refuse](ScriptReplay/Reading.v#L98), [next_fix](ScriptReplay/Reading.v#L105), [scan_branch](ScriptReplay/Reading.v#L109), [scan_label](ScriptReplay/Reading.v#L118), [observe_control](ScriptReplay/Reading.v#L137), [observe_escape](ScriptReplay/Reading.v#L140), [matching](ScriptReplay/Reading.v#L144), [mismatch](ScriptReplay/Reading.v#L148).

## [ScriptReplay/Realizers.v](ScriptReplay/Realizers.v)

- **Definitions** — [usubst1](ScriptReplay/Realizers.v#L12), [usubst2](ScriptReplay/Realizers.v#L13), [ueval](ScriptReplay/Realizers.v#L43), [udiv](ScriptReplay/Realizers.v#L47).
- **Inductive types and relations** — [uterm](ScriptReplay/Realizers.v#L15), [ustep](ScriptReplay/Realizers.v#L22), [usteps](ScriptReplay/Realizers.v#L37).
- **Lemmas** — [uterm_no_step](ScriptReplay/Realizers.v#L51), [ustep_det](ScriptReplay/Realizers.v#L54), [usteps_trans](ScriptReplay/Realizers.v#L63), [usteps_app](ScriptReplay/Realizers.v#L66), [usteps_confluent](ScriptReplay/Realizers.v#L70), [ueval_det](ScriptReplay/Realizers.v#L77), [ueval_not_div](ScriptReplay/Realizers.v#L84), [ueval_step](ScriptReplay/Realizers.v#L89), [ueval_steps](ScriptReplay/Realizers.v#L97), [udiv_step](ScriptReplay/Realizers.v#L100), [udiv_steps](ScriptReplay/Realizers.v#L108), [ueval_app_lam](ScriptReplay/Realizers.v#L112).

## [ScriptReplay/SemSubst.v](ScriptReplay/SemSubst.v)

- **Definitions** — [penv_ren](ScriptReplay/SemSubst.v#L21), [renv_ren](ScriptReplay/SemSubst.v#L23), [penv_subst](ScriptReplay/SemSubst.v#L84), [renv_subst](ScriptReplay/SemSubst.v#L86), [rconsA](ScriptReplay/SemSubst.v#L161), [rconsB](ScriptReplay/SemSubst.v#L163).
- **Lemmas** — [tPV_via](ScriptReplay/SemSubst.v#L13), [tPC_via](ScriptReplay/SemSubst.v#L16), [renv_ren_diag](ScriptReplay/SemSubst.v#L26), [renv_ren_up_V](ScriptReplay/SemSubst.v#L29), [renv_ren_up_C](ScriptReplay/SemSubst.v#L33), [renv_ren_eq](ScriptReplay/SemSubst.v#L37), [sem_ren](ScriptReplay/SemSubst.v#L43), [sem_renP_V](ScriptReplay/SemSubst.v#L66), [sem_renP_C](ScriptReplay/SemSubst.v#L69), [penv_ren_shiftV](ScriptReplay/SemSubst.v#L73), [penv_ren_shiftC](ScriptReplay/SemSubst.v#L75), [renv_ren_shiftV](ScriptReplay/SemSubst.v#L77), [renv_ren_shiftC](ScriptReplay/SemSubst.v#L79), [renv_subst_diag](ScriptReplay/SemSubst.v#L90), [shiftV_P](ScriptReplay/SemSubst.v#L98), [shiftV_PC](ScriptReplay/SemSubst.v#L100), [shiftV_R](ScriptReplay/SemSubst.v#L102), [shiftV_RC](ScriptReplay/SemSubst.v#L104), [shiftC_P](ScriptReplay/SemSubst.v#L108), [shiftC_PC](ScriptReplay/SemSubst.v#L110), [shiftC_R](ScriptReplay/SemSubst.v#L112), [shiftC_RC](ScriptReplay/SemSubst.v#L114), [renv_subst_up_V](ScriptReplay/SemSubst.v#L127), [renv_subst_up_C](ScriptReplay/SemSubst.v#L133), [sem_subst](ScriptReplay/SemSubst.v#L139).
- **Theorems** — [sem_vinst](ScriptReplay/SemSubst.v#L166), [sem_cinst](ScriptReplay/SemSubst.v#L172).

## [ScriptReplay/Soundness.v](ScriptReplay/Soundness.v)

- **Definitions** — [valid](ScriptReplay/Soundness.v#L11).
- **Lemmas** — [serel_var](ScriptReplay/Soundness.v#L17), [den_inst_vl](ScriptReplay/Soundness.v#L23), [den_inst_vty](ScriptReplay/Soundness.v#L31), [den_inst_cty](ScriptReplay/Soundness.v#L39), [den_inst_ltm](ScriptReplay/Soundness.v#L47), [holds_lift_vl](ScriptReplay/Soundness.v#L58), [holds_lift_vty](ScriptReplay/Soundness.v#L63), [holds_lift_cty](ScriptReplay/Soundness.v#L68), [hyps_map](ScriptReplay/Soundness.v#L73), [holds_PEqC](ScriptReplay/Soundness.v#L79), [skof_lstep](ScriptReplay/Soundness.v#L88), [den_lstep](ScriptReplay/Soundness.v#L98), [lconv_holds](ScriptReplay/Soundness.v#L124), [sound_Conv](ScriptReplay/Soundness.v#L135), [sound_ImpI](ScriptReplay/Soundness.v#L138), [sound_ImpE](ScriptReplay/Soundness.v#L144), [sound_AllVI](ScriptReplay/Soundness.v#L147), [sound_AllVE](ScriptReplay/Soundness.v#L153), [sound_AllLI](ScriptReplay/Soundness.v#L159), [sound_AllLE](ScriptReplay/Soundness.v#L166), [sound_AllTVI](ScriptReplay/Soundness.v#L173), [sound_AllTVE](ScriptReplay/Soundness.v#L179), [sound_AllTCI](ScriptReplay/Soundness.v#L185), [sound_AllTCE](ScriptReplay/Soundness.v#L191), [sound_Refl](ScriptReplay/Soundness.v#L197), [sound_Subst](ScriptReplay/Soundness.v#L200), [sub1](ScriptReplay/Soundness.v#L211), [sub2](ScriptReplay/Soundness.v#L214), [beta_step](ScriptReplay/Soundness.v#L217), [per_step](ScriptReplay/Soundness.v#L220), [PEqC_typed](ScriptReplay/Soundness.v#L223), [req_rconsV_rel](ScriptReplay/Soundness.v#L230), [req_rconsC_rel](ScriptReplay/Soundness.v#L233), [sound_BetaU](ScriptReplay/Soundness.v#L238), [sound_BetaLam](ScriptReplay/Soundness.v#L241), [sound_BetaTV](ScriptReplay/Soundness.v#L249), [sound_BetaTC](ScriptReplay/Soundness.v#L256), [sound_BetaTrue](ScriptReplay/Soundness.v#L263), [sound_BetaFalse](ScriptReplay/Soundness.v#L269), [sound_BetaProd](ScriptReplay/Soundness.v#L275), [sound_Fix](ScriptReplay/Soundness.v#L285), [sound_EtaU](ScriptReplay/Soundness.v#L294), [eta_body](ScriptReplay/Soundness.v#L303), [sound_EtaArr](ScriptReplay/Soundness.v#L311), [sound_EtaTV](ScriptReplay/Soundness.v#L320), [sound_EtaTC](ScriptReplay/Soundness.v#L326), [sound_SurjPair](ScriptReplay/Soundness.v#L332), [sound_CongApp](ScriptReplay/Soundness.v#L347), [sound_CongTAppV](ScriptReplay/Soundness.v#L354), [sound_CongTAppC](ScriptReplay/Soundness.v#L364), [sound_CongRecB](ScriptReplay/Soundness.v#L374), [sound_XiLam](ScriptReplay/Soundness.v#L389), [sound_XiTLamV](ScriptReplay/Soundness.v#L402), [sound_XiTLamC](ScriptReplay/Soundness.v#L417), [sound_XiProd](ScriptReplay/Soundness.v#L432), [sound_XiFix](ScriptReplay/Soundness.v#L446), [sound_ErrApp](ScriptReplay/Soundness.v#L467), [sound_ErrAppV](ScriptReplay/Soundness.v#L471), [sound_ErrAppC](ScriptReplay/Soundness.v#L475), [sound_IndB](ScriptReplay/Soundness.v#L479), [sound_TrueNeFalse](ScriptReplay/Soundness.v#L487), [srenv_eq_wf](ScriptReplay/Soundness.v#L492), [sound_IdExtV](ScriptReplay/Soundness.v#L495), [sound_IdExtC](ScriptReplay/Soundness.v#L508), [sound_AdmEq](ScriptReplay/Soundness.v#L523), [lift_den](ScriptReplay/Soundness.v#L532), [usubst1_shift](ScriptReplay/Soundness.v#L538), [sound_FixInd](ScriptReplay/Soundness.v#L541), [sound_CompRel](ScriptReplay/Soundness.v#L583).
- **Theorems** — [soundness](ScriptReplay/Soundness.v#L617).

## [ScriptReplay/TT.v](ScriptReplay/TT.v)

- **Definitions** — [crel](ScriptReplay/TT.v#L12), [cconv](ScriptReplay/TT.v#L41), [dperp](ScriptReplay/TT.v#L82), [TTr](ScriptReplay/TT.v#L85), [closedR](ScriptReplay/TT.v#L90).
- **Lemmas** — [obsEq_refl](ScriptReplay/TT.v#L14), [obsEq_sym](ScriptReplay/TT.v#L16), [obsEq_trans](ScriptReplay/TT.v#L18), [TT_incl](ScriptReplay/TT.v#L21), [perp_anti](ScriptReplay/TT.v#L24), [TT_mono](ScriptReplay/TT.v#L27), [perp_TT](ScriptReplay/TT.v#L31), [TT_idem](ScriptReplay/TT.v#L34), [TT_TTclosed](ScriptReplay/TT.v#L37), [perp_conv](ScriptReplay/TT.v#L43), [TT_conv](ScriptReplay/TT.v#L46), [perp_diag_l](ScriptReplay/TT.v#L54), [TT_sym](ScriptReplay/TT.v#L63), [TT_trans](ScriptReplay/TT.v#L68), [TTr_incl](ScriptReplay/TT.v#L93), [TT_TTr](ScriptReplay/TT.v#L96), [TTr_idem](ScriptReplay/TT.v#L100), [TTr_mono](ScriptReplay/TT.v#L106), [TTr_sides](ScriptReplay/TT.v#L110), [TTr_conv](ScriptReplay/TT.v#L118), [TTr_left](ScriptReplay/TT.v#L126), [TTr_right](ScriptReplay/TT.v#L132), [TTr_id](ScriptReplay/TT.v#L139), [TT_iff_gen](ScriptReplay/TT.v#L150), [plug_err](ScriptReplay/TT.v#L155), [ueval_usteps](ScriptReplay/TT.v#L161), [obsEq_err](ScriptReplay/TT.v#L164), [TTr_expand](ScriptReplay/TT.v#L172), [closedR_expand](ScriptReplay/TT.v#L179), [closedR_err](ScriptReplay/TT.v#L183), [closedR_fix0](ScriptReplay/TT.v#L189), [closedR_fix_approx](ScriptReplay/TT.v#L198), [TT_fix_approx](ScriptReplay/TT.v#L210).

## [ScriptReplay/Twin.v](ScriptReplay/Twin.v)

- **Definitions** — [X](ScriptReplay/Twin.v#L10), [Q](ScriptReplay/Twin.v#L11), [outbox](ScriptReplay/Twin.v#L12), [inbox](ScriptReplay/Twin.v#L13), [empty_out](ScriptReplay/Twin.v#L14), [empty_in](ScriptReplay/Twin.v#L15), [send_push](ScriptReplay/Twin.v#L16), [send_tail](ScriptReplay/Twin.v#L19), [send_body](ScriptReplay/Twin.v#L21), [transmit](ScriptReplay/Twin.v#L22), [pending](ScriptReplay/Twin.v#L25), [reenter](ScriptReplay/Twin.v#L27), [recv_pull](ScriptReplay/Twin.v#L29), [recv_tail](ScriptReplay/Twin.v#L31), [recv_body](ScriptReplay/Twin.v#L33), [receive](ScriptReplay/Twin.v#L34), [invoke](ScriptReplay/Twin.v#L35), [first](ScriptReplay/Twin.v#L37), [boot](ScriptReplay/Twin.v#L38), [capture_start](ScriptReplay/Twin.v#L39), [allocator](ScriptReplay/Twin.v#L40), [actual](ScriptReplay/Twin.v#L44).
- **Lemmas** — [allocator_typed](ScriptReplay/Twin.v#L42).
- **Theorems** — [actual_typed](ScriptReplay/Twin.v#L45).

## [ScriptReplay/TwinAdequacy.v](ScriptReplay/TwinAdequacy.v)

- **Lemmas** — [follow_silent](ScriptReplay/TwinAdequacy.v#L11), [run_keys](ScriptReplay/TwinAdequacy.v#L17), [observation_dec](ScriptReplay/TwinAdequacy.v#L20), [observed_boundary](ScriptReplay/TwinAdequacy.v#L26), [recognize](ScriptReplay/TwinAdequacy.v#L38).
- **Theorems** — [reflect](ScriptReplay/TwinAdequacy.v#L62).

## [ScriptReplay/TwinClosure.v](ScriptReplay/TwinClosure.v)

- **Definitions** — [closed_env](ScriptReplay/TwinClosure.v#L13).
- **Lemmas** — [closed_escape](ScriptReplay/TwinClosure.v#L9), [close_val_at](ScriptReplay/TwinClosure.v#L14), [close_cmd_at](ScriptReplay/TwinClosure.v#L16), [close_cons](ScriptReplay/TwinClosure.v#L18), [close_effects](ScriptReplay/TwinClosure.v#L20), [close_label](ScriptReplay/TwinClosure.v#L22), [close_frame](ScriptReplay/TwinClosure.v#L28), [close_recur](ScriptReplay/TwinClosure.v#L31), [close_activation](ScriptReplay/TwinClosure.v#L33), [close_dict](ScriptReplay/TwinClosure.v#L37), [close_blank_out](ScriptReplay/TwinClosure.v#L43), [close_blank_in](ScriptReplay/TwinClosure.v#L44), [close_represent](ScriptReplay/TwinClosure.v#L48), [close_take_after](ScriptReplay/TwinClosure.v#L53).

## [ScriptReplay/TwinHead.v](ScriptReplay/TwinHead.v)

- **Definitions** — [cast_labels](ScriptReplay/TwinHead.v#L10).
- **Lemmas** — [public_source](ScriptReplay/TwinHead.v#L15), [packet_at_cast](ScriptReplay/TwinHead.v#L18).

## [ScriptReplay/TwinMethods.v](ScriptReplay/TwinMethods.v)

- **Definitions** — [frame](ScriptReplay/TwinMethods.v#L10), [recur](ScriptReplay/TwinMethods.v#L11), [activation](ScriptReplay/TwinMethods.v#L12), [sender](ScriptReplay/TwinMethods.v#L13), [receiver](ScriptReplay/TwinMethods.v#L14), [dict](ScriptReplay/TwinMethods.v#L15), [enter](ScriptReplay/TwinMethods.v#L16), [blank_out](ScriptReplay/TwinMethods.v#L17), [blank_in](ScriptReplay/TwinMethods.v#L18), [represent](ScriptReplay/TwinMethods.v#L19), [take_after](ScriptReplay/TwinMethods.v#L20), [install](ScriptReplay/TwinMethods.v#L22), [ucps](ScriptReplay/TwinMethods.v#L38), [send_env](ScriptReplay/TwinMethods.v#L39), [recv_env](ScriptReplay/TwinMethods.v#L40), [decode](ScriptReplay/TwinMethods.v#L41), [create_env](ScriptReplay/TwinMethods.v#L63), [resume_creator](ScriptReplay/TwinMethods.v#L122).
- **Lemmas** — [entering](ScriptReplay/TwinMethods.v#L23), [before_send](ScriptReplay/TwinMethods.v#L42), [before_recv](ScriptReplay/TwinMethods.v#L51), [before_create](ScriptReplay/TwinMethods.v#L64), [create_call](ScriptReplay/TwinMethods.v#L72), [stored_value](ScriptReplay/TwinMethods.v#L79), [pending_value](ScriptReplay/TwinMethods.v#L81), [inbox_law](ScriptReplay/TwinMethods.v#L87), [outbox_law](ScriptReplay/TwinMethods.v#L94), [send_header](ScriptReplay/TwinMethods.v#L105), [recv_header](ScriptReplay/TwinMethods.v#L109), [send_return](ScriptReplay/TwinMethods.v#L113), [send_take](ScriptReplay/TwinMethods.v#L117), [wake](ScriptReplay/TwinMethods.v#L123), [send_pushes](ScriptReplay/TwinMethods.v#L128), [recv_misses](ScriptReplay/TwinMethods.v#L142), [recv_delivers](ScriptReplay/TwinMethods.v#L146), [recv_pulls](ScriptReplay/TwinMethods.v#L151), [prefix_wrong](ScriptReplay/TwinMethods.v#L172), [create_refuses_cast](ScriptReplay/TwinMethods.v#L180), [create_refuses_end](ScriptReplay/TwinMethods.v#L183), [send_refuses_create](ScriptReplay/TwinMethods.v#L185), [send_refuses_end](ScriptReplay/TwinMethods.v#L188), [send_refuses_label](ScriptReplay/TwinMethods.v#L191), [recv_refuses_label](ScriptReplay/TwinMethods.v#L195), [empty_out_denies](ScriptReplay/TwinMethods.v#L199), [empty_in_denies](ScriptReplay/TwinMethods.v#L205).

## [ScriptReplay/TwinPackets.v](ScriptReplay/TwinPackets.v)

- **Definitions** — [create_word](ScriptReplay/TwinPackets.v#L10), [send_word](ScriptReplay/TwinPackets.v#L11), [recv_word](ScriptReplay/TwinPackets.v#L12), [client](ScriptReplay/TwinPackets.v#L13), [accept](ScriptReplay/TwinPackets.v#L14).
- **Lemmas** — [enter_client](ScriptReplay/TwinPackets.v#L16), [unfurl](ScriptReplay/TwinPackets.v#L21), [expose](ScriptReplay/TwinPackets.v#L25), [packet_new](ScriptReplay/TwinPackets.v#L30), [packet_return](ScriptReplay/TwinPackets.v#L37), [packet_decodes](ScriptReplay/TwinPackets.v#L42), [packet_miss](ScriptReplay/TwinPackets.v#L48), [packet_deliver](ScriptReplay/TwinPackets.v#L54), [packet_take](ScriptReplay/TwinPackets.v#L63), [packet_push](ScriptReplay/TwinPackets.v#L71), [packet_pull](ScriptReplay/TwinPackets.v#L81), [new_refuses_cast](ScriptReplay/TwinPackets.v#L92), [new_refuses_end](ScriptReplay/TwinPackets.v#L94), [cast_refuses_creation](ScriptReplay/TwinPackets.v#L96), [cast_refuses_end](ScriptReplay/TwinPackets.v#L99), [cast_refuses_sender](ScriptReplay/TwinPackets.v#L102), [cast_refuses_receiver](ScriptReplay/TwinPackets.v#L105), [cast_refuses_empty_out](ScriptReplay/TwinPackets.v#L108), [cast_refuses_empty_in](ScriptReplay/TwinPackets.v#L111).

## [ScriptReplay/TwinReading.v](ScriptReplay/TwinReading.v)

- **Lemmas** — [recognize_birth](ScriptReplay/TwinReading.v#L11), [birth_reads](ScriptReplay/TwinReading.v#L17), [recognize_send](ScriptReplay/TwinReading.v#L24), [recognize_recv](ScriptReplay/TwinReading.v#L30), [recognize_cast](ScriptReplay/TwinReading.v#L37), [cast_reads](ScriptReplay/TwinReading.v#L50).

## [ScriptReplay/TwinRealization.v](ScriptReplay/TwinRealization.v)

- **Lemmas** — [issued](ScriptReplay/TwinRealization.v#L11), [realize_dialogue](ScriptReplay/TwinRealization.v#L19).
- **Theorems** — [realize](ScriptReplay/TwinRealization.v#L31).

## [ScriptReplay/TwinRecognition.v](ScriptReplay/TwinRecognition.v)

- **Lemmas** — [head_step](ScriptReplay/TwinRecognition.v#L12), [head_end](ScriptReplay/TwinRecognition.v#L25).

## [ScriptReplay/TwinSimulation.v](ScriptReplay/TwinSimulation.v)

- **Definitions** — [related](ScriptReplay/TwinSimulation.v#L14), [cast_input](ScriptReplay/TwinSimulation.v#L36).
- **Lemmas** — [initial_related](ScriptReplay/TwinSimulation.v#L15), [value_closed](ScriptReplay/TwinSimulation.v#L21), [registered](ScriptReplay/TwinSimulation.v#L26), [cast_context](ScriptReplay/TwinSimulation.v#L39).
- **Theorems** — [simulation](ScriptReplay/TwinSimulation.v#L52).

## [ScriptReplay/TwinSpines.v](ScriptReplay/TwinSpines.v)

- **Inductive types and relations** — [spine](ScriptReplay/TwinSpines.v#L12).
- **Lemmas** — [replug](ScriptReplay/TwinSpines.v#L17), [expand_spine](ScriptReplay/TwinSpines.v#L19), [unspine](ScriptReplay/TwinSpines.v#L21), [creation_parts](ScriptReplay/TwinSpines.v#L32), [inspection_parts](ScriptReplay/TwinSpines.v#L37), [view_quiet](ScriptReplay/TwinSpines.v#L47).

## [ScriptReplay/TwinWire.v](ScriptReplay/TwinWire.v)

- **Definitions** — [word](ScriptReplay/TwinWire.v#L7).
- **Lemmas** — [encode_cons](ScriptReplay/TwinWire.v#L15).

## [ScriptReplay/TwinWorld.v](ScriptReplay/TwinWorld.v)

- **Definitions** — [client](ScriptReplay/TwinWorld.v#L15), [environment](ScriptReplay/TwinWorld.v#L16), [send_out](ScriptReplay/TwinWorld.v#L18), [receive_in](ScriptReplay/TwinWorld.v#L20), [value](ScriptReplay/TwinWorld.v#L22), [ledger](ScriptReplay/TwinWorld.v#L23), [forget](ScriptReplay/TwinWorld.v#L24), [names](ScriptReplay/TwinWorld.v#L25), [owns](ScriptReplay/TwinWorld.v#L34), [represents](ScriptReplay/TwinWorld.v#L42), [interprets](ScriptReplay/TwinWorld.v#L43).
- **Inductive types and relations** — [message](ScriptReplay/TwinWorld.v#L17), [carries](ScriptReplay/TwinWorld.v#L37).
- **Records** — [owner](ScriptReplay/TwinWorld.v#L14), [token](ScriptReplay/TwinWorld.v#L21).
- **Lemmas** — [stable_names](ScriptReplay/TwinWorld.v#L27), [extend_names](ScriptReplay/TwinWorld.v#L29), [new_name](ScriptReplay/TwinWorld.v#L31), [owns_grow](ScriptReplay/TwinWorld.v#L44), [carries_grow](ScriptReplay/TwinWorld.v#L47), [extends](ScriptReplay/TwinWorld.v#L50), [member_public](ScriptReplay/TwinWorld.v#L57), [identify_member](ScriptReplay/TwinWorld.v#L59), [use_names](ScriptReplay/TwinWorld.v#L62), [resume_owner](ScriptReplay/TwinWorld.v#L67), [resume_test](ScriptReplay/TwinWorld.v#L70), [scoped_atoms](ScriptReplay/TwinWorld.v#L74), [scoped_stack](ScriptReplay/TwinWorld.v#L78), [well_scoped](ScriptReplay/TwinWorld.v#L81), [scope_birth](ScriptReplay/TwinWorld.v#L84), [scope_test](ScriptReplay/TwinWorld.v#L87).

## [ScriptReplay/TypedInterface.v](ScriptReplay/TypedInterface.v)

- **Definitions** — [input](ScriptReplay/TypedInterface.v#L45), [output](ScriptReplay/TypedInterface.v#L46).
- **Lemmas** — [generator_inst](ScriptReplay/TypedInterface.v#L10), [option_inst](ScriptReplay/TypedInterface.v#L12), [run_producer](ScriptReplay/TypedInterface.v#L16), [emit_new](ScriptReplay/TypedInterface.v#L22), [emit_inj](ScriptReplay/TypedInterface.v#L27), [emit_match](ScriptReplay/TypedInterface.v#L33), [input_var](ScriptReplay/TypedInterface.v#L47), [self](ScriptReplay/TypedInterface.v#L49).

## [ScriptReplay/Unwind.v](ScriptReplay/Unwind.v)

- **Definitions** — [ap_sub](ScriptReplay/Unwind.v#L56), [term_obs](ScriptReplay/Unwind.v#L192), [apK](ScriptReplay/Unwind.v#L209), [obs](ScriptReplay/Unwind.v#L259), [obsEq](ScriptReplay/Unwind.v#L306), [perp](ScriptReplay/Unwind.v#L309), [TT](ScriptReplay/Unwind.v#L311), [TTclosed](ScriptReplay/Unwind.v#L313).
- **Recursive definitions** — [apC_ind'](ScriptReplay/Unwind.v#L34), [uc_ind'](ScriptReplay/Unwind.v#L38).
- **Inductive types and relations** — [apV](ScriptReplay/Unwind.v#L11), [apC](ScriptReplay/Unwind.v#L17), [nsteps](ScriptReplay/Unwind.v#L153).
- **Lemmas** — [ap_refl](ScriptReplay/Unwind.v#L42), [ap_mono](ScriptReplay/Unwind.v#L46), [ap_ren](ScriptReplay/Unwind.v#L51), [ap_sub_up](ScriptReplay/Unwind.v#L58), [ap_subst](ScriptReplay/Unwind.v#L63), [ap_usubst1](ScriptReplay/Unwind.v#L72), [ap_usubst2](ScriptReplay/Unwind.v#L78), [ap_fwd](ScriptReplay/Unwind.v#L96), [ap_bwd](ScriptReplay/Unwind.v#L121), [usteps_nsteps](ScriptReplay/Unwind.v#L157), [nsteps_usteps](ScriptReplay/Unwind.v#L160), [ap_fwd_run](ScriptReplay/Unwind.v#L164), [ap_bwd_run](ScriptReplay/Unwind.v#L173), [ap_plug](ScriptReplay/Unwind.v#L185), [ap_obs](ScriptReplay/Unwind.v#L194), [ap_obs_r](ScriptReplay/Unwind.v#L200), [apK_refl](ScriptReplay/Unwind.v#L210), [apK_ren](ScriptReplay/Unwind.v#L213), [ap_plug2](ScriptReplay/Unwind.v#L217), [ap_escape](ScriptReplay/Unwind.v#L220), [transfer_fwd](ScriptReplay/Unwind.v#L223), [transfer_bwd](ScriptReplay/Unwind.v#L233), [choose_fwd](ScriptReplay/Unwind.v#L243), [choose_bwd](ScriptReplay/Unwind.v#L251), [execution_fwd](ScriptReplay/Unwind.v#L261), [execution_bwd](ScriptReplay/Unwind.v#L276), [plug_step](ScriptReplay/Unwind.v#L315), [plug_steps](ScriptReplay/Unwind.v#L318), [obsEq_steps](ScriptReplay/Unwind.v#L321), [loop_aux](ScriptReplay/Unwind.v#L325), [loop_no_eval](ScriptReplay/Unwind.v#L332), [TT_expand](ScriptReplay/Unwind.v#L336), [loop_div](ScriptReplay/Unwind.v#L344), [TT_fix0](ScriptReplay/Unwind.v#L351).
- **Theorems** — [unwind_fix](ScriptReplay/Unwind.v#L290), [unwind_fixN](ScriptReplay/Unwind.v#L296), [TT_fixind](ScriptReplay/Unwind.v#L359).
- **Explicit induction schemes** — [apV_ind'](ScriptReplay/Unwind.v#L33), [uv_ind'](ScriptReplay/Unwind.v#L37).

## [ScriptReplay/gen/UC_syntax.v](ScriptReplay/gen/UC_syntax.v)

- **Recursive definitions** — [Core.ren_uv](ScriptReplay/gen/UC_syntax.v#L128), [Core.ren_uc](ScriptReplay/gen/UC_syntax.v#L136), [Core.subst_uv](ScriptReplay/gen/UC_syntax.v#L160), [Core.subst_uc](ScriptReplay/gen/UC_syntax.v#L168), [Core.idSubst_uv](ScriptReplay/gen/UC_syntax.v#L198), [Core.idSubst_uc](ScriptReplay/gen/UC_syntax.v#L210), [Core.extRen_uv](ScriptReplay/gen/UC_syntax.v#L252), [Core.extRen_uc](ScriptReplay/gen/UC_syntax.v#L264), [Core.ext_uv](ScriptReplay/gen/UC_syntax.v#L315), [Core.ext_uc](ScriptReplay/gen/UC_syntax.v#L327), [Core.compRenRen_uv](ScriptReplay/gen/UC_syntax.v#L373), [Core.compRenRen_uc](ScriptReplay/gen/UC_syntax.v#L385), [Core.compRenSubst_uv](ScriptReplay/gen/UC_syntax.v#L438), [Core.compRenSubst_uc](ScriptReplay/gen/UC_syntax.v#L452), [Core.compSubstRen_uv](ScriptReplay/gen/UC_syntax.v#L518), [Core.compSubstRen_uc](ScriptReplay/gen/UC_syntax.v#L533), [Core.compSubstSubst_uv](ScriptReplay/gen/UC_syntax.v#L601), [Core.compSubstSubst_uc](ScriptReplay/gen/UC_syntax.v#L616), [Core.rinst_inst_uv](ScriptReplay/gen/UC_syntax.v#L781), [Core.rinst_inst_uc](ScriptReplay/gen/UC_syntax.v#L793).
- **Inductive types and relations** — [Core.uv](ScriptReplay/gen/UC_syntax.v#L8), [Core.uc](ScriptReplay/gen/UC_syntax.v#L14).
- **Classes** — [Core.Up_uc](ScriptReplay/gen/UC_syntax.v#L923), [Core.Up_uc](ScriptReplay/gen/UC_syntax.v#L923), [Core.Up_uv](ScriptReplay/gen/UC_syntax.v#L926), [Core.Up_uv](ScriptReplay/gen/UC_syntax.v#L926).
- **Lemmas** — [Core.congr_UTru](ScriptReplay/gen/UC_syntax.v#L28), [Core.congr_UFls](ScriptReplay/gen/UC_syntax.v#L33), [Core.congr_UPair](ScriptReplay/gen/UC_syntax.v#L38), [Core.congr_UThunk](ScriptReplay/gen/UC_syntax.v#L45), [Core.congr_UForce](ScriptReplay/gen/UC_syntax.v#L50), [Core.congr_ULam](ScriptReplay/gen/UC_syntax.v#L55), [Core.congr_UApp](ScriptReplay/gen/UC_syntax.v#L60), [Core.congr_URecB](ScriptReplay/gen/UC_syntax.v#L67), [Core.congr_URecProd](ScriptReplay/gen/UC_syntax.v#L77), [Core.congr_UHalt](ScriptReplay/gen/UC_syntax.v#L84), [Core.congr_UErr](ScriptReplay/gen/UC_syntax.v#L89), [Core.congr_UFix](ScriptReplay/gen/UC_syntax.v#L94), [Core.congr_UFixN](ScriptReplay/gen/UC_syntax.v#L99), [Core.congr_UCatch](ScriptReplay/gen/UC_syntax.v#L106), [Core.congr_UAbort](ScriptReplay/gen/UC_syntax.v#L111), [Core.congr_UChoose](ScriptReplay/gen/UC_syntax.v#L116), [Core.upRen_uv_uv](ScriptReplay/gen/UC_syntax.v#L123), [Core.up_uv_uv](ScriptReplay/gen/UC_syntax.v#L155), [Core.upId_uv_uv](ScriptReplay/gen/UC_syntax.v#L188), [Core.upExtRen_uv_uv](ScriptReplay/gen/UC_syntax.v#L242), [Core.upExt_uv_uv](ScriptReplay/gen/UC_syntax.v#L304), [Core.up_ren_ren_uv_uv](ScriptReplay/gen/UC_syntax.v#L366), [Core.up_ren_subst_uv_uv](ScriptReplay/gen/UC_syntax.v#L427), [Core.up_subst_ren_uv_uv](ScriptReplay/gen/UC_syntax.v#L496), [Core.up_subst_subst_uv_uv](ScriptReplay/gen/UC_syntax.v#L579), [Core.renRen_uv](ScriptReplay/gen/UC_syntax.v#L662), [Core.renRen'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L668), [Core.renRen_uc](ScriptReplay/gen/UC_syntax.v#L675), [Core.renRen'_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L681), [Core.renSubst_uv](ScriptReplay/gen/UC_syntax.v#L688), [Core.renSubst_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L694), [Core.renSubst_uc](ScriptReplay/gen/UC_syntax.v#L701), [Core.renSubst_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L707), [Core.substRen_uv](ScriptReplay/gen/UC_syntax.v#L714), [Core.substRen_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L721), [Core.substRen_uc](ScriptReplay/gen/UC_syntax.v#L728), [Core.substRen_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L735), [Core.substSubst_uv](ScriptReplay/gen/UC_syntax.v#L742), [Core.substSubst_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L749), [Core.substSubst_uc](ScriptReplay/gen/UC_syntax.v#L756), [Core.substSubst_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L763), [Core.rinstInst_up_uv_uv](ScriptReplay/gen/UC_syntax.v#L770), [Core.rinstInst'_uv](ScriptReplay/gen/UC_syntax.v#L834), [Core.rinstInst'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L840), [Core.rinstInst'_uc](ScriptReplay/gen/UC_syntax.v#L846), [Core.rinstInst'_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L852), [Core.instId'_uv](ScriptReplay/gen/UC_syntax.v#L858), [Core.instId'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L863), [Core.instId'_uc](ScriptReplay/gen/UC_syntax.v#L868), [Core.instId'_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L873), [Core.rinstId'_uv](ScriptReplay/gen/UC_syntax.v#L878), [Core.rinstId'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L883), [Core.rinstId'_uc](ScriptReplay/gen/UC_syntax.v#L888), [Core.rinstId'_uc_pointwise](ScriptReplay/gen/UC_syntax.v#L893), [Core.varL'_uv](ScriptReplay/gen/UC_syntax.v#L898), [Core.varL'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L904), [Core.varLRen'_uv](ScriptReplay/gen/UC_syntax.v#L910), [Core.varLRen'_uv_pointwise](ScriptReplay/gen/UC_syntax.v#L916).
- **Instances** — [Core.Subst_uc](ScriptReplay/gen/UC_syntax.v#L929), [Core.Subst_uv](ScriptReplay/gen/UC_syntax.v#L931), [Core.Up_uv_uv](ScriptReplay/gen/UC_syntax.v#L933), [Core.Ren_uc](ScriptReplay/gen/UC_syntax.v#L935), [Core.Ren_uv](ScriptReplay/gen/UC_syntax.v#L937), [Core.VarInstance_uv](ScriptReplay/gen/UC_syntax.v#L940), [Core.subst_uc_morphism](ScriptReplay/gen/UC_syntax.v#L969), [Core.subst_uc_morphism2](ScriptReplay/gen/UC_syntax.v#L979), [Core.subst_uv_morphism](ScriptReplay/gen/UC_syntax.v#L987), [Core.subst_uv_morphism2](ScriptReplay/gen/UC_syntax.v#L997), [Core.ren_uc_morphism](ScriptReplay/gen/UC_syntax.v#L1005), [Core.ren_uc_morphism2](ScriptReplay/gen/UC_syntax.v#L1014), [Core.ren_uv_morphism](ScriptReplay/gen/UC_syntax.v#L1022), [Core.ren_uv_morphism2](ScriptReplay/gen/UC_syntax.v#L1031).
