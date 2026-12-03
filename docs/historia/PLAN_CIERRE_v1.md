# Plan de cierre, versión 1 (archivada)

Sustituida el 3 de diciembre de 2026 por la versión 2, escrita después de leer BB completo: [../../PLAN_CIERRE.md](../../PLAN_CIERRE.md).

Jorge Navani Bautista Serrano. 2 de diciembre de 2026. Para lo que falta, sustituye a
[docs/historia/PLAN_SEMINARIO.md](PLAN_SEMINARIO.md), del que están hechas las fases S1–S4 y la
sesión 1 de S5.

**Meta.** Publicar en GitHub un seminario de diez sesiones en el que cada afirmación es un teorema verificado y que
una persona puede seguir sin el autor al lado. Antes de eso, el repositorio sube a GitHub en privado, como respaldo
y para que la integración continua corra por primera vez.

## 1. Dónde estamos

| Pieza | Estado |
|---|---|
| Biblioteca `ToposIA` | 26 módulos, unas 4 500 líneas, 582 declaraciones congeladas. Sin `sorry`, sólo los tres axiomas estándar; 53 de 53 mutantes detectados; oráculo independiente en 400 redes. **Terminada.** |
| Documentos | README, [RELATO](../RELATO.md) (nuevo), [GUÍA](../GUIA.md) con las diez sesiones en cuatro capas, NOTACION e INSTALAR |
| Kit del seminario | sesión 1 completa, **pendiente de tu aprobación**; las sesiones 2–10 sólo existen en la GUÍA |
| Verificación | `scripts/verify.sh`: todo en verde, en menos de dos minutos |
| Publicación | nada publicado: no hay remoto y todos los commits son locales |

## 2. Lo que cambió con la revisión humana

Al explicar todo de principio a fin en lenguaje llano ([docs/RELATO.md](../RELATO.md)) salieron estas correcciones.
Están en Lean, en la documentación y en git.

| # | Corrección | Dónde |
|---|---|---|
| C1 | **Decidir no depende de ninguna ley.** La fusión de `xn` no decide el dato por una colisión: `(0,0)` y `(1,1)` le dan la misma actividad. El cifrado de un solo uso sólo explica que la información sea cero, y eso sí requiere ruido uniforme. Antes se mezclaban las dos cosas | GUÍA 1.2–1.3; notas; docstrings de `XorNet`, `Gluing` y `Main` |
| C2 | **Las tres situaciones de una red real.** Sin colisiones se decide todo: es el nuevo teorema `decided_of_injective`, y la tang de `xn` decide todo por `XorNet.tang_injective`. Con ruido de soporte completo no se decide nada. En medio está lo interesante: actividades discretas, ruido acotado (decidir es separar con margen) y agrupamientos. Antes decía «la teoría muerde cuando hay ruido», que es impreciso | Lean; GUÍA 1.5; notas §7; README; RELATO |
| C3 | **Información disponible no es información utilizable** (Xu et al. 2020; Pimentel et al. 2020) | GUÍA 7.3 |
| C4 | **Decidir es una sonda sin restricciones y sin error**, el puente con lo que ya conoce la gente de ML (Alain y Bengio 2016; Belinkov 2022) | GUÍA; notas §1; NOTACION |
| C5 | **Agrupamientos.** El «Lo que NO dice» de la GUÍA 5.5 era impreciso. Ahora dice que los agrupamientos no son monótonos y que los estimadores por cubetas miden agrupamiento (Goldfeld et al. 2019) | GUÍA 5.5 |
| C6 | **Simetría en su contexto.** Pesos compartidos por órbitas (Ravanbakhsh et al. 2017); «equivariante es convolución» (Kondor y Trivedi 2018) | GUÍA 8.2 |
| C7 | **Referencias verificadas.** Once nuevas en la GUÍA; el temario del curso de Pérez Buendía (UNAM) y su artículo en español sobre dualidad de Stone; Calculemus, ejercicios de Lean 4 en español; el choque de notación «estado» | GUÍA; NOTACION |
| C8 | **Formato de las sesiones, con el método de Sutton y Barto.** Motivación humana al principio, Lean que se puede saltar, ejercicios opcionales marcados con *, y resumen y notas bibliográficas al final | sesión 1 |
| C9 | **El relato.** Lo que hacemos, de principio a fin, para quien llega por primera vez | docs/RELATO.md |

## 3. Definición de terminado (v1.0, la versión pública)

- [ ] Aprobaste la sesión 1: formato y contenido.
- [ ] Las sesiones 2–4 están completas con ese formato: notas, demostración en vivo, y ejercicios con soluciones
      verificadas.
- [ ] Las sesiones 5–10 tienen una ficha de una página: objetivo, lectura, plan de 90 minutos, ejercicios
      propuestos, trampas y referencias. La teoría ya está en la GUÍA.
- [ ] `verify.sh` está en verde en un clon limpio, con mutación, y la integración continua está en verde en GitHub.
- [ ] Hay `CITATION.cff`, todos los enlaces relativos funcionan y no hay rutas de esta máquina ni archivos de
      terceros.

Lo que no esté en esta lista no bloquea la publicación.

## 4. Fases

### F1. Tu revisión (punto de control)

Lee [Seminario/Sesion01/NOTAS.md](../../Seminario/Sesion01/NOTAS.md) y [docs/RELATO.md](../RELATO.md). Si el formato te
convence, las sesiones 2–4 lo copian; si no, se corrige aquí primero, porque es más barato corregir una sesión que
cuatro. En el mismo momento decides lo de la §5: dónde, con qué nombre y con qué correo se sube.

### F2. Subir a GitHub en privado (minutos, con tu OK)

1. Si eliges el correo noreply (P4), reescribir el autor de los commits, con respaldo previo de `.git`.
2. `gh repo create <nombre> --private --source . --push`.
3. Ver la primera corrida de la integración continua y corregir lo que falle.

A partir de aquí, cada commit se sube al terminar su tarea.

### F3. Sesiones 2–4 completas (yo; una jornada por sesión)

| Sesión | Pregunta | Demostración en vivo | Ejercicios, con soluciones verificadas | Lectura |
|---|---|---|---|---|
| 2 | ¿Por qué hace falta cirugía? Del grafo al sitio | `ofEdges`; el Γ̄ y el orden X de `res`, calculados con `decide`; los contraejemplos de `Errata` | las cubiertas y los puntos maximales y minimales de `xn` y `res`; qué capas son puntas; acíclica una lista de aristas | BB §1.3–1.5 |
| 3 | ¿Qué es el topos de una red? | los valores de verdad como conjuntos inferiores (`truthEquiv`); un poset de tres puntos; la topología generada por los forks | los valores de verdad de un poset pequeño; su negación; el tercero excluido falla | BB §1.5; Caramello y Lafforgue, III.1 |
| 4 | ¿Qué hace la red en cada punto? | los pasos locales de `xn`; la sección global es el paso hacia adelante; la red `tn` | un paso local a mano; la tang queda determinada por sus puntas; otra red donde la tang no es el límite | BB §1.3 |

Cada sesión lleva notas de 5 a 8 páginas con el formato de la sesión 1, un `Demo.lean`, y `Ejercicios.lean` y
`Soluciones.lean` emparejados. `scripts/check_seminar.py` las verifica sin cambios.

### F4. Fichas de las sesiones 5–10 (yo; una jornada)

Una página por sesión. Los kits completos se escriben durante el seminario, una semana antes de cada sesión.

### F5. Preparar la versión pública (yo; media jornada)

1. `CITATION.cff` con tu nombre y la licencia.
2. Un comprobador de enlaces relativos para todos los `.md`, que se agrega a `verify.sh`.
3. Clon limpio, `verify.sh` con mutación, y medir las descargas, que INSTALAR todavía marca como «no medido».
4. Revisar que no haya rutas de esta máquina, correos ni archivos de terceros. Hoy no hay ninguno.

### F6. Hacerlo público (tu OK)

Hacer público el repositorio, poner el tag v1.0 y publicar un *release* con un párrafo del RELATO.

### F7. Ensayo general (tú, con alguien)

Instalar desde cero en otra máquina siguiendo INSTALAR y dar la sesión 1 a un colega, o a ti mismo con cronómetro.
Cada fricción que aparezca se anota y se corrige, y el resultado es v1.1.

## 5. Decisiones de publicación (tuyas, en F1)

| # | Decisión | Opciones | Recomendación |
|---|---|---|---|
| P1 | Dónde | tu cuenta de GitHub (`gh` ya tiene una sesión abierta) / una organización | tu cuenta |
| P2 | Nombre | `topos-ia`, `topos-ia-core`, otro | `topos-ia` |
| P3 | Visibilidad | privado primero, público al terminar / público ya | privado primero |
| P4 | Correo de los commits | dejar `nav@localhost` / reescribirlos con tu correo *noreply* de GitHub | *noreply*: los commits quedan ligados a tu perfil sin exponer tu correo. Reescribir es seguro ahora, porque nada se ha publicado |

## 6. Lo que no haremos ahora

* Matemáticas nuevas, como la mitad difícil de Vigneaux, Ω infinito o los *stacks*: son proyectos de la sesión 10.
* Más herramientas de verificación, salvo que algo falle.
* Una traducción al inglés: después de la primera ronda del seminario.
* Diapositivas: las notas en Markdown y Lean en vivo bastan (D8).

## 7. Riesgos

| Riesgo | Mitigación |
|---|---|
| Inestabilidad de la RAM (dos BSOD) | el respaldo en GitHub desde F2; un commit por tarea; compilar con `nice` y sin compilaciones simultáneas |
| La integración continua nunca ha corrido en GitHub | se prueba en privado (F2), antes de que nadie lo vea |
| Que crezca el alcance | la definición de terminado (§3) es el criterio de parada |
| Que las sesiones 5–10 se atrasen durante el seminario | la GUÍA y las fichas ya tienen la teoría; cada kit se escribe una semana antes |

## 8. Orden y esfuerzo

| Fase | Quién | Esfuerzo |
|---|---|---|
| F1 | tú | una lectura y cuatro decisiones |
| F2 | yo, con tu OK | minutos, más la primera corrida de la integración continua |
| F3 | yo | tres jornadas |
| F4 | yo | una jornada |
| F5 | yo | media jornada |
| F6 | tú decides, yo ejecuto | minutos |
| F7 | tú y un colega | una tarde |

Puntos de control tuyos: F1, F2 y F6.
