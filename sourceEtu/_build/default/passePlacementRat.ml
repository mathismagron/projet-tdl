(* Module de la passe de placement mémoire *)
(* doit être conforme à l'interface Passe *)
open Tds
open Ast
open Type

type t1 = Ast.AstType.programme
type t2 = Ast.AstPlacement.programme

(* analyse_placement_instruction : int -> string -> AstType.instruction -> (AstPlacement.instruction * int) *)
(* Paramètre depl : le déplacement courant *)
(* Paramètre reg : le registre de base *)
(* Paramètre i : l'instruction à analyser *)
(* Calcule le placement mémoire et transforme l'instruction
en une instruction de type AstPlacement.instruction *)
(* Retourne l'instruction transformée et le nouveau déplacement *)
let rec analyse_placement_instruction depl reg i =
  match i with
  | AstType.Declaration (info, e) ->
    begin
      match info_ast_to_info info with
      | InfoVar (_, t, _, _) ->
        (* Modifier l'adresse de la variable *)
        modifier_adresse_variable depl reg info;
        (* Le nouveau déplacement est incrémenté de la taille du type *)
        (AstPlacement.Declaration (info, e), depl + getTaille t)
      | _ -> failwith "Erreur interne: InfoVar attendu"
    end
  | AstType.Affectation (info, e) ->
    (AstPlacement.Affectation (info, e), depl)
  | AstType.AffichageInt e ->
    (AstPlacement.AffichageInt e, depl)
  | AstType.AffichageRat e ->
    (AstPlacement.AffichageRat e, depl)
  | AstType.AffichageBool e ->
    (AstPlacement.AffichageBool e, depl)
  | AstType.Conditionnelle (c, bt, be) ->
    let nbt = analyse_placement_bloc depl reg bt in
    let nbe = analyse_placement_bloc depl reg be in
    (AstPlacement.Conditionnelle (c, nbt, nbe), depl)
  | AstType.TantQue (c, b) ->
    let nb = analyse_placement_bloc depl reg b in
    (AstPlacement.TantQue (c, nb), depl)
  | AstType.Retour (e, info) ->
    begin
      match info_ast_to_info info with
      | InfoFun (_, tr, tp) ->
        (* Taille du retour *)
        let taille_retour = getTaille tr in
        (* Taille des paramètres *)
        let taille_params = List.fold_left (fun acc t -> acc + getTaille t) 0 tp in
        (AstPlacement.Retour (e, taille_retour, taille_params), depl)
      | _ -> failwith "Erreur interne: InfoFun attendu"
    end
  | AstType.Empty ->
    (AstPlacement.Empty, depl)


(* analyse_placement_bloc : int -> string -> AstType.bloc -> AstPlacement.bloc *)
(* Paramètre depl : le déplacement courant *)
(* Paramètre reg : le registre de base *)
(* Paramètre li : liste d'instructions à analyser *)
(* Calcule le placement mémoire et transforme le bloc en un bloc de type AstPlacement.bloc *)
and analyse_placement_bloc depl reg li =
  match li with
  | [] -> ([], 0)
  | i :: q ->
    let (ni, ndepl) = analyse_placement_instruction depl reg i in
    let (nq, taille_q) = analyse_placement_bloc ndepl reg q in
    (ni :: nq, (ndepl - depl) + taille_q)


(* analyse_placement_parametre : int -> info_ast -> int *)
(* Paramètre depl : le déplacement courant (négatif par rapport à LB) *)
(* Paramètre info : l'information du paramètre *)
(* Place le paramètre en mémoire et retourne le nouveau déplacement *)
let analyse_placement_parametre depl info =
  match info_ast_to_info info with
  | InfoVar (_, t, _, _) ->
    let taille = getTaille t in
    let nouveau_depl = depl - taille in
    modifier_adresse_variable nouveau_depl "LB" info;
    nouveau_depl
  | _ -> failwith "Erreur interne: InfoVar attendu"


(* analyse_placement_parametres : info_ast list -> unit *)
(* Paramètre lp : liste des paramètres *)
(* Place tous les paramètres en mémoire (en partant de -1 pour le dernier) *)
let analyse_placement_parametres lp =
  (* On traite les paramètres de droite à gauche *)
  (* fold_right : f a1 (f a2 (f a3 ... (f an acc))) *)
  let _ = List.fold_right (fun info depl -> analyse_placement_parametre depl info) lp 0 in
  ()


(* analyse_placement_fonction : AstType.fonction -> AstPlacement.fonction *)
(* Paramètre : la fonction à analyser *)
(* Calcule le placement mémoire et transforme la fonction
en une fonction de type AstPlacement.fonction *)
let analyse_placement_fonction (AstType.Fonction (info, lp, li)) =
  (* Placer les paramètres *)
  analyse_placement_parametres lp;
  (* Analyser le bloc de la fonction avec déplacement initial de 3 par rapport à LB *)
  let nli = analyse_placement_bloc 3 "LB" li in
  (* Retourner la fonction transformée *)
  AstPlacement.Fonction (info, lp, nli)


(* analyser : AstType.programme -> AstPlacement.programme *)
(* Paramètre : le programme à analyser *)
(* Calcule le placement mémoire et transforme le programme
en un programme de type AstPlacement.programme *)
let analyser (AstType.Programme (fonctions, prog)) =
  let nf = List.map analyse_placement_fonction fonctions in
  (* Le bloc principal utilise le registre SB avec déplacement initial de 0 *)
  let nb = analyse_placement_bloc 0 "SB" prog in
  AstPlacement.Programme (nf, nb)
