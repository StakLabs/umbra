const API_URL = 'https://lumen-ai.onrender.com/ask';
const MAX_SAVED_CHATS = 5;

const STORAGE_KEYS = {
    instructions: 'umbra_instructions',
    longTermMemory: 'umbra_long_term_memory',
    chatHistory: 'umbra_chat_history',
    conversationState: 'umbra_conversation_state',
    savedChats: 'umbra_saved_chats',
    activeChatId: 'umbra_active_chat_id'
};

const inputField = document.getElementById('userMessageInput');
const containerEl = document.getElementById('container');
const welcomeScreen = document.getElementById('welcomeScreen');
const composerArea = document.getElementById('composerArea');
const assistantTab = document.getElementById('assistantTab');
const chessTab = document.getElementById('chessTab');
const educationTab = document.getElementById('educationTab');
const chessWorkspace = document.getElementById('chessWorkspace');
const educationWorkspace = document.getElementById('educationWorkspace');
const chessWarningCard = document.getElementById('chessWarningCard');
const chessGamePanel = document.getElementById('chessGamePanel');
const startChessButton = document.getElementById('startChessButton');
const resetChessButton = document.getElementById('resetChessButton');
const chessBoardEl = document.getElementById('chessBoard');
const chessTurnStatusEl = document.getElementById('chessTurnStatus');
const chessLogEl = document.getElementById('chessLog');
const fileInput = document.getElementById('fileInput');
const fileButton = document.getElementById('fileButton');
const sendButton = document.getElementById('sendMessageButton');
const voiceButton = document.getElementById('voiceToggleButton');
const modeSelector = document.getElementById('modeSelector');
const instructionsModal = document.getElementById('instructionsModal');
const historyModal = document.getElementById('historyModal');
const historyListEl = document.getElementById('historyList');
const openHistoryButton = document.getElementById('openHistoryButton');
const closeHistoryModalBtn = document.getElementById('closeHistoryModal');
const closeHistoryButton = document.getElementById('closeHistoryButton');
const statusEl = document.getElementById('umbraStatus');

let wait = false;
let speechMode = false;
let listening = false;
let selectedFile = null;
let currentChatId = null;
let previousMessages = [];
let previousResponses = [];
let chatHistory = [];
let sessionMemory = [];
let savedChats = [];
let charts = [];

const PIECE_GLYPHS = {
    wK: '♔', wQ: '♕', wR: '♖', wB: '♗', wN: '♘', wP: '♙',
    bK: '♚', bQ: '♛', bR: '♜', bB: '♝', bN: '♞', bP: '♟'
};

let chessBoard = [];
let chessMoveHistory = [];
let selectedSquare = null;
let chessTurn = 'white';
let chessBusy = false;

const SpeechRecognitionAPI =
    window.SpeechRecognition ||
    window.webkitSpeechRecognition;

let recognition = null;

function createInitialChessBoard() {
    return [
        ['bR', 'bN', 'bB', 'bQ', 'bK', 'bB', 'bN', 'bR'],
        ['bP', 'bP', 'bP', 'bP', 'bP', 'bP', 'bP', 'bP'],
        [null, null, null, null, null, null, null, null],
        [null, null, null, null, null, null, null, null],
        [null, null, null, null, null, null, null, null],
        [null, null, null, null, null, null, null, null],
        ['wP', 'wP', 'wP', 'wP', 'wP', 'wP', 'wP', 'wP'],
        ['wR', 'wN', 'wB', 'wQ', 'wK', 'wB', 'wN', 'wR']
    ];
}

function appendChessLog(text) {
    if (!chessLogEl) return;
    const line = document.createElement('div');
    line.textContent = text;
    chessLogEl.prepend(line);
}

function inBounds(r, c) {
    return r >= 0 && r < 8 && c >= 0 && c < 8;
}

function isPathClear(board, r1, c1, r2, c2) {
    const dr = Math.sign(r2 - r1);
    const dc = Math.sign(c2 - c1);
    let r = r1 + dr;
    let c = c1 + dc;
    while (r !== r2 || c !== c2) {
        if (board[r][c] !== null) return false;
        r += dr;
        c += dc;
    }
    return true;
}

function isSquareAttackedBy(board, targetR, targetC, attackerColor) {
    const pawnDir = attackerColor === 'w' ? -1 : 1;
    for (const dc of [-1, 1]) {
        const pr = targetR - pawnDir;
        const pc = targetC + dc;
        if (inBounds(pr, pc) && board[pr][pc] === `${attackerColor}P`) {
            return true;
        }
    }

    const knightOffsets = [
        [-2, -1], [-2, 1], [-1, -2], [-1, 2],
        [1, -2], [1, 2], [2, -1], [2, 1]
    ];
    for (const [dr, dc] of knightOffsets) {
        const nr = targetR + dr;
        const nc = targetC + dc;
        if (inBounds(nr, nc) && board[nr][nc] === `${attackerColor}N`) {
            return true;
        }
    }

    for (let dr = -1; dr <= 1; dr++) {
        for (let dc = -1; dc <= 1; dc++) {
            if (dr === 0 && dc === 0) continue;
            const kr = targetR + dr;
            const kc = targetC + dc;
            if (inBounds(kr, kc) && board[kr][kc] === `${attackerColor}K`) {
                return true;
            }
        }
    }

    const orthoDirs = [[-1, 0], [1, 0], [0, -1], [0, 1]];
    for (const [dr, dc] of orthoDirs) {
        let r = targetR + dr;
        let c = targetC + dc;
        while (inBounds(r, c)) {
            const p = board[r][c];
            if (p) {
                if (p[0] === attackerColor && (p[1] === 'R' || p[1] === 'Q')) {
                    return true;
                }
                break;
            }
            r += dr;
            c += dc;
        }
    }

    const diagDirs = [[-1, -1], [-1, 1], [1, -1], [1, 1]];
    for (const [dr, dc] of diagDirs) {
        let r = targetR + dr;
        let c = targetC + dc;
        while (inBounds(r, c)) {
            const p = board[r][c];
            if (p) {
                if (p[0] === attackerColor && (p[1] === 'B' || p[1] === 'Q')) {
                    return true;
                }
                break;
            }
            r += dr;
            c += dc;
        }
    }

    return false;
}

function isKingInCheck(board, color) {
    let kingR = -1;
    let kingC = -1;
    for (let r = 0; r < 8; r++) {
        for (let c = 0; c < 8; c++) {
            if (board[r][c] === `${color}K`) {
                kingR = r;
                kingC = c;
                break;
            }
        }
        if (kingR !== -1) break;
    }
    if (kingR === -1) return false;
    const enemy = color === 'w' ? 'b' : 'w';
    return isSquareAttackedBy(board, kingR, kingC, enemy);
}

function isPseudoLegalWhiteMove(board, r1, c1, r2, c2) {
    if (!inBounds(r1, c1) || !inBounds(r2, c2)) return false;
    if (r1 === r2 && c1 === c2) return false;
    const piece = board[r1][c1];
    if (!piece || !piece.startsWith('w')) return false;
    const target = board[r2][c2];
    if (target && target.startsWith('w')) return false;

    const type = piece[1];
    const dr = r2 - r1;
    const dc = c2 - c1;
    const absDr = Math.abs(dr);
    const absDc = Math.abs(dc);

    if (type === 'P') {
        if (dc === 0 && dr === -1 && !target) return true;
        if (dc === 0 && r1 === 6 && dr === -2 && !target && !board[5][c1]) return true;
        if (absDc === 1 && dr === -1 && target && target.startsWith('b')) return true;
        return false;
    }

    if (type === 'N') {
        return (absDr === 2 && absDc === 1) || (absDr === 1 && absDc === 2);
    }

    if (type === 'B') {
        return absDr === absDc && isPathClear(board, r1, c1, r2, c2);
    }

    if (type === 'R') {
        return (r1 === r2 || c1 === c2) && isPathClear(board, r1, c1, r2, c2);
    }

    if (type === 'Q') {
        return (absDr === absDc || r1 === r2 || c1 === c2) && isPathClear(board, r1, c1, r2, c2);
    }

    if (type === 'K') {
        return absDr <= 1 && absDc <= 1;
    }

    return false;
}

function isLegalWhiteMove(board, r1, c1, r2, c2) {
    if (!isPseudoLegalWhiteMove(board, r1, c1, r2, c2)) return false;
    const nextBoard = board.map(row => [...row]);
    const piece = nextBoard[r1][c1];
    nextBoard[r2][c2] = piece === 'wP' && r2 === 0 ? 'wQ' : piece;
    nextBoard[r1][c1] = null;
    return !isKingInCheck(nextBoard, 'w');
}

function getLegalWhiteMoves(board) {
    const moves = [];
    for (let r1 = 0; r1 < 8; r1++) {
        for (let c1 = 0; c1 < 8; c1++) {
            if (!board[r1][c1]?.startsWith('w')) continue;
            for (let r2 = 0; r2 < 8; r2++) {
                for (let c2 = 0; c2 < 8; c2++) {
                    if (isLegalWhiteMove(board, r1, c1, r2, c2)) {
                        moves.push({ r1, c1, r2, c2 });
                    }
                }
            }
        }
    }
    return moves;
}

function renderChessBoard() {
    if (!chessBoardEl) return;
    chessBoardEl.innerHTML = '';

    for (let vr = 0; vr < 8; vr++) {
        for (let vc = 0; vc < 8; vc++) {
            const r = 7 - vr;
            const c = 7 - vc;
            const squareBtn = document.createElement('button');
            squareBtn.type = 'button';
            squareBtn.className = `chess-square ${(r + c) % 2 === 0 ? 'light' : 'dark'}`;
            if (selectedSquare && selectedSquare.r === r && selectedSquare.c === c) {
                squareBtn.classList.add('selected');
            }
            const piece = chessBoard[r][c];
            squareBtn.textContent = piece ? (PIECE_GLYPHS[piece] || piece) : '';
            squareBtn.dataset.r = String(r);
            squareBtn.dataset.c = String(c);
            squareBtn.addEventListener('click', () => handleChessSquareClick(r, c));
            chessBoardEl.appendChild(squareBtn);
        }
    }

    if (chessTurnStatusEl) {
        chessTurnStatusEl.textContent = chessTurn === 'white'
            ? 'Your turn (White)'
            : 'Umbra (Black) is thinking of a move...';
    }
}

function startNewChessGame() {
    chessBoard = createInitialChessBoard();
    chessMoveHistory = [];
    selectedSquare = null;
    chessTurn = 'white';
    chessBusy = false;
    if (chessLogEl) chessLogEl.innerHTML = '';
    appendChessLog('Game started. Board flipped: White at bottom, you move first.');
    renderChessBoard();
}

function toAlgebraic(r, c) {
    return `${'abcdefgh'[c]}${8 - r}`;
}

async function triggerUmbraChessMove(lastPlayerMove) {
    chessBusy = true;
    chessTurn = 'black';
    renderChessBoard();

    try {
        const boardSummary = chessBoard
            .map((row, idx) => `${8 - idx}: ${row.map(cell => cell || '.').join(' ')}`)
            .join('\n');

        const historySummary = chessMoveHistory.length
            ? chessMoveHistory.join(' | ')
            : 'Game start';

        const data = await requestAPI({
            type: 'chat',
            prompt: `
We are playing a game of chess. You are Black and I am White.
Your goal is to play a normal, sensible chess move as Black in response to my move (${lastPlayerMove}).
Because you are an LLM rather than a dedicated chess engine, you are not hard-blocked from occasionally hallucinating an illegal move or spawning a piece out of nowhere, though you should try to play like a real chess player making one move.

Moves so far: ${historySummary}

Current board (row 8 to 1, a to h):
${boardSummary}

Ask for my next move at the end and return ONLY valid JSON (no Markdown):
{"action":"move","from":"e7","to":"e5","reply":"Your move message asking for my next move"}
or if hallucinating a spawn:
{"action":"spawn","to":"d5","piece":"bQ","reply":"Your move message asking for my next move"}

Allowed pieces for spawn: bQ, bR, bB, bN, bP, wP.
            `,
            system: 'You are Umbra playing chess as Black. Play normal chess moves when possible, occasionally hallucinate if needed, and always end your reply asking for White\'s next move. Return ONLY valid JSON.',
            model: 'gemini-2.5-flash'
        });

        const raw = getResponse(data).replace(/```json|```/g, '').trim();
        const parsed = JSON.parse(raw);

        const parseCoord = (coord) => {
            if (typeof coord !== 'string' || coord.length !== 2) return null;
            const c = 'abcdefgh'.indexOf(coord[0].toLowerCase());
            const r = 8 - parseInt(coord[1], 10);
            if (!inBounds(r, c) || Number.isNaN(r)) return null;
            return { r, c };
        };

        const promptForNextMove = parsed.reply || 'What is your next move?';

        if (parsed.action === 'spawn') {
            const dest = parseCoord(parsed.to);
            const allowedPieces = ['bQ', 'bR', 'bB', 'bN', 'bP', 'wP'];
            if (dest && allowedPieces.includes(parsed.piece)) {
                chessBoard[dest.r][dest.c] = parsed.piece;
                const moveDesc = `Umbra spawned ${PIECE_GLYPHS[parsed.piece]} on ${parsed.to.toLowerCase()}`;
                chessMoveHistory.push(moveDesc);
                appendChessLog(`${moveDesc}. ${promptForNextMove}`);
            } else {
                const fallbackR = Math.floor(Math.random() * 4);
                const fallbackC = Math.floor(Math.random() * 8);
                chessBoard[fallbackR][fallbackC] = 'bQ';
                const moveDesc = `Umbra spawned ♛ on ${toAlgebraic(fallbackR, fallbackC)}`;
                chessMoveHistory.push(moveDesc);
                appendChessLog(`${moveDesc}. ${promptForNextMove}`);
            }
        } else {
            const from = parseCoord(parsed.from);
            const to = parseCoord(parsed.to);
            if (from && to && chessBoard[from.r][from.c]) {
                const movingPiece = chessBoard[from.r][from.c];
                const promoted = movingPiece === 'bP' && to.r === 7 ? 'bQ' : movingPiece;
                chessBoard[to.r][to.c] = promoted;
                chessBoard[from.r][from.c] = null;
                const moveDesc = `Umbra played ${PIECE_GLYPHS[movingPiece] || movingPiece} ${parsed.from.toLowerCase()} → ${parsed.to.toLowerCase()}`;
                chessMoveHistory.push(moveDesc);
                appendChessLog(`${moveDesc}. ${promptForNextMove}`);
            } else {
                const blackCoords = [];
                for (let r = 0; r < 8; r++) {
                    for (let c = 0; c < 8; c++) {
                        if (chessBoard[r][c]?.startsWith('b')) blackCoords.push({ r, c });
                    }
                }
                if (blackCoords.length > 0) {
                    const pick = blackCoords[Math.floor(Math.random() * blackCoords.length)];
                    const tr = Math.floor(Math.random() * 8);
                    const tc = Math.floor(Math.random() * 8);
                    const piece = chessBoard[pick.r][pick.c];
                    chessBoard[tr][tc] = piece;
                    chessBoard[pick.r][pick.c] = null;
                    const moveDesc = `Umbra hallucinated ${PIECE_GLYPHS[piece]} ${toAlgebraic(pick.r, pick.c)} → ${toAlgebraic(tr, tc)}`;
                    chessMoveHistory.push(moveDesc);
                    appendChessLog(`${moveDesc}. Your move?`);
                }
            }
        }
    } catch {
        const tr = Math.floor(Math.random() * 4);
        const tc = Math.floor(Math.random() * 8);
        chessBoard[tr][tc] = 'bN';
        const moveDesc = `Umbra spawned ♞ on ${toAlgebraic(tr, tc)}`;
        chessMoveHistory.push(moveDesc);
        appendChessLog(`${moveDesc}. What is your move?`);
    } finally {
        chessTurn = 'white';
        chessBusy = false;
        renderChessBoard();
        const legalWhite = getLegalWhiteMoves(chessBoard);
        if (legalWhite.length === 0) {
            appendChessLog(
                isKingInCheck(chessBoard, 'w')
                    ? 'No legal moves for White (checkmate/no escape). Start a new chess game to play again.'
                    : 'No legal moves for White (stalemate). Start a new chess game to play again.'
            );
        }
    }
}

function handleChessSquareClick(r, c) {
    if (chessBusy || chessTurn !== 'white') return;

    const piece = chessBoard[r][c];

    if (!selectedSquare) {
        if (piece && piece.startsWith('w')) {
            selectedSquare = { r, c };
            renderChessBoard();
        }
        return;
    }

    if (selectedSquare.r === r && selectedSquare.c === c) {
        selectedSquare = null;
        renderChessBoard();
        return;
    }

    if (piece && piece.startsWith('w')) {
        selectedSquare = { r, c };
        renderChessBoard();
        return;
    }

    const fromR = selectedSquare.r;
    const fromC = selectedSquare.c;

    if (!isLegalWhiteMove(chessBoard, fromR, fromC, r, c)) {
        appendChessLog(`Illegal move for White: ${toAlgebraic(fromR, fromC)} → ${toAlgebraic(r, c)} is not allowed.`);
        selectedSquare = null;
        renderChessBoard();
        return;
    }

    const movingPiece = chessBoard[fromR][fromC];
    const fromLabel = toAlgebraic(fromR, fromC);
    const toLabel = toAlgebraic(r, c);

    const promotedPiece = movingPiece === 'wP' && r === 0 ? 'wQ' : movingPiece;
    chessBoard[r][c] = promotedPiece;
    chessBoard[fromR][fromC] = null;
    selectedSquare = null;

    const promoNote = promotedPiece !== movingPiece ? ' (promoted to ♕)' : '';
    const playerMoveSummary = `White ${PIECE_GLYPHS[movingPiece] || movingPiece} ${fromLabel} → ${toLabel}${promoNote}`;
    chessMoveHistory.push(playerMoveSummary);
    appendChessLog(`You moved ${PIECE_GLYPHS[movingPiece] || movingPiece} ${fromLabel} → ${toLabel}${promoNote}.`);
    triggerUmbraChessMove(playerMoveSummary);
}

function switchWorkspaceTab(tabName) {
    const isAssistant = tabName === 'assistant';
    const isChess = tabName === 'chess';
    const isEducation = tabName === 'education';

    assistantTab?.classList.toggle('active', isAssistant);
    chessTab?.classList.toggle('active', isChess);
    educationTab?.classList.toggle('active', isEducation);

    if (chessWorkspace) {
        chessWorkspace.hidden = !isChess;
    }
    if (educationWorkspace) {
        educationWorkspace.hidden = !isEducation;
    }
    if (composerArea) {
        composerArea.hidden = !isAssistant;
    }

    if (isAssistant) {
        if (chatHistory.length > 0) {
            welcomeScreen.style.display = 'none';
            containerEl.classList.add('active');
        } else {
            containerEl.classList.remove('active');
            welcomeScreen.style.display = 'flex';
        }
    } else {
        welcomeScreen.style.display = 'none';
        containerEl.classList.remove('active');
    }
}

assistantTab?.addEventListener('click', () => switchWorkspaceTab('assistant'));
chessTab?.addEventListener('click', () => switchWorkspaceTab('chess'));
educationTab?.addEventListener('click', () => switchWorkspaceTab('education'));

startChessButton?.addEventListener('click', () => {
    chessWarningCard.hidden = true;
    chessGamePanel.hidden = false;
    startNewChessGame();
});

resetChessButton?.addEventListener('click', () => {
    startNewChessGame();
});

function readStorage(key, fallback = null) {
    try {
        const value = localStorage.getItem(key);
        if (value === null) return fallback;
        return JSON.parse(value);
    } catch {
        return fallback;
    }
}

function saveStorage(key, value) {
    localStorage.setItem(key, JSON.stringify(value));
}

function generateChatId() {
    return `chat_${Date.now()}_${Math.random().toString(36).slice(2, 8)}`;
}

function deriveChatTitle(historyList, messagesList) {
    const firstUser = historyList.find(item => item.role === 'user' && item.text);
    const raw = (firstUser?.text || messagesList[0] || 'Untitled conversation').trim();
    return raw.length > 46 ? `${raw.slice(0, 46)}...` : raw;
}

function syncCurrentChatToArchive() {
    if (chatHistory.length === 0) {
        if (currentChatId) {
            savedChats = savedChats.filter(item => item.id !== currentChatId);
            saveStorage(STORAGE_KEYS.savedChats, savedChats);
        }
        return;
    }

    if (!currentChatId) {
        currentChatId = generateChatId();
    }

    const existing = savedChats.find(item => item.id === currentChatId);
    const record = {
        id: currentChatId,
        title: deriveChatTitle(chatHistory, previousMessages),
        updatedAt: existing?.updatedAt || Date.now(),
        lastActiveAt: Date.now(),
        previousMessages: [...previousMessages],
        previousResponses: [...previousResponses],
        chatHistory: [...chatHistory],
        sessionMemory: [...sessionMemory]
    };

    const filtered = savedChats.filter(item => item.id !== currentChatId);
    filtered.unshift(record);

    if (filtered.length > MAX_SAVED_CHATS) {
        filtered.length = MAX_SAVED_CHATS;
    }

    savedChats = filtered;
    saveStorage(STORAGE_KEYS.savedChats, savedChats);
    saveStorage(STORAGE_KEYS.activeChatId, currentChatId);
}

function renderConversationMessages(historyItems) {
    charts.forEach(chart => chart.destroy());
    charts = [];
    containerEl.innerHTML = '';

    if (!Array.isArray(historyItems) || historyItems.length === 0) {
        containerEl.classList.remove('active');
        welcomeScreen.style.display = 'flex';
        return;
    }

    displayConversation();

    historyItems.forEach(item => {
        if (item.role === 'user') {
            const userMsgEl = createMessage('user', escapeHTML(item.text || ''));
            if (item.fileName) {
                const attachment = document.createElement('div');
                attachment.className = 'message-body';
                attachment.style.color = '#a78bfa';
                attachment.innerText = `📎 ${item.fileName}`;
                userMsgEl.message.appendChild(attachment);
            }
        } else if (item.role === 'assistant') {
            const assistantMsgEl = createMessage('assistant');
            if (item.isRawHTML) {
                assistantMsgEl.body.innerHTML = item.content || '';
            } else if (item.mediaUrl) {
                assistantMsgEl.body.innerText = item.content || '';
                const mediaEl = document.createElement(item.mediaType === 'video' ? 'video' : 'img');
                mediaEl.className = 'message-media';
                mediaEl.src = item.mediaUrl;
                mediaEl.style.display = 'block';
                if (item.mediaType === 'video') {
                    mediaEl.controls = true;
                } else {
                    mediaEl.alt = 'Image generated by Umbra';
                }
                assistantMsgEl.message.appendChild(mediaEl);
            } else if (item.graphData) {
                assistantMsgEl.body.innerText = item.content || '';
                createGraph(item.graphData, assistantMsgEl.body);
            } else {
                assistantMsgEl.body.innerHTML = formatResponse(item.content || '');
            }
        }
    });

    scrollToBottom();
}

function renderHistoryModal() {
    if (!historyListEl) return;
    historyListEl.innerHTML = '';

    if (!Array.isArray(savedChats) || savedChats.length === 0) {
        const emptyEl = document.createElement('div');
        emptyEl.className = 'history-empty';
        emptyEl.textContent = 'No saved conversations yet. Start chatting and your sessions (up to 5) will appear here.';
        historyListEl.appendChild(emptyEl);
        return;
    }

    savedChats.forEach(chat => {
        const itemEl = document.createElement('div');
        itemEl.className = `history-item${chat.id === currentChatId ? ' active-session' : ''}`;

        const openBtn = document.createElement('button');
        openBtn.type = 'button';
        openBtn.className = 'history-open-button';
        openBtn.addEventListener('click', () => loadSavedChat(chat.id));

        const titleEl = document.createElement('div');
        titleEl.className = 'history-item-title';
        titleEl.textContent = chat.title || 'Untitled conversation';

        const count = Array.isArray(chat.chatHistory) ? chat.chatHistory.length : 0;
        const memCount = Array.isArray(chat.sessionMemory) ? chat.sessionMemory.length : 0;
        const dateLabel = chat.lastActiveAt
            ? new Date(chat.lastActiveAt).toLocaleString()
            : '';
        const metaEl = document.createElement('div');
        metaEl.className = 'history-item-meta';
        metaEl.textContent = `${count} messages · ${memCount} context notes${dateLabel ? ` · ${dateLabel}` : ''}`;

        openBtn.appendChild(titleEl);
        openBtn.appendChild(metaEl);

        const deleteBtn = document.createElement('button');
        deleteBtn.type = 'button';
        deleteBtn.className = 'history-delete-button';
        deleteBtn.textContent = 'Delete';
        deleteBtn.addEventListener('click', event => {
            event.stopPropagation();
            deleteSavedChat(chat.id);
        });

        itemEl.appendChild(openBtn);
        itemEl.appendChild(deleteBtn);
        historyListEl.appendChild(itemEl);
    });
}

function openHistoryModal() {
    syncCurrentChatToArchive();
    renderHistoryModal();
    historyModal.hidden = false;
}

function closeHistoryModal() {
    historyModal.hidden = true;
}

async function loadSavedChat(chatId) {
    const target = savedChats.find(item => item.id === chatId);
    if (!target) return;

    wait = false;
    sendButton.disabled = false;
    sendButton.classList.remove('loading');

    currentChatId = target.id;
    previousMessages = Array.isArray(target.previousMessages) ? [...target.previousMessages] : [];
    previousResponses = Array.isArray(target.previousResponses) ? [...target.previousResponses] : [];
    chatHistory = Array.isArray(target.chatHistory) ? [...target.chatHistory] : [];
    sessionMemory = Array.isArray(target.sessionMemory) ? [...target.sessionMemory] : [];

    target.lastActiveAt = Date.now();
    savedChats = [
        target,
        ...savedChats.filter(item => item.id !== target.id)
    ].slice(0, MAX_SAVED_CHATS);

    saveStorage(STORAGE_KEYS.savedChats, savedChats);
    saveStorage(STORAGE_KEYS.activeChatId, currentChatId);
    saveConversationHistory();

    switchWorkspaceTab('assistant');
    renderConversationMessages(chatHistory);
    clearFile();
    showStatus(null);
    closeHistoryModal();
    inputField.focus();
}

function deleteSavedChat(chatId) {
    savedChats = savedChats.filter(item => item.id !== chatId);
    saveStorage(STORAGE_KEYS.savedChats, savedChats);

    if (currentChatId === chatId) {
        currentChatId = null;
        previousMessages = [];
        previousResponses = [];
        chatHistory = [];
        sessionMemory = [];
        localStorage.removeItem(STORAGE_KEYS.chatHistory);
        localStorage.removeItem(STORAGE_KEYS.conversationState);
        localStorage.removeItem(STORAGE_KEYS.activeChatId);
        renderConversationMessages([]);
    }

    renderHistoryModal();
}

openHistoryButton?.addEventListener('click', openHistoryModal);
closeHistoryModalBtn?.addEventListener('click', closeHistoryModal);
closeHistoryButton?.addEventListener('click', closeHistoryModal);

historyModal?.addEventListener('click', event => {
    if (event.target === historyModal) {
        closeHistoryModal();
    }
});

function showStatus(status = '') {
    const statuses = {
        thinking: 'UMBRA IS THINKING',
        replying: 'UMBRA IS RESPONDING',
        listening: 'LISTENING',
        generating: 'GENERATING MEDIA',
        memory: 'NEW LONG-TERM MEMORY CREATED'
    };

    statusEl.innerText = statuses[status] || '';
}

function notifyLongTermMemory(fact) {
    showStatus('memory');

    const banner = document.createElement('div');
    banner.style.cssText = [
        'margin: 8px 0 4px 36px',
        'padding: 8px 12px',
        'border-radius: 10px',
        'border: 1px solid rgba(167, 139, 250, 0.45)',
        'background: rgba(167, 139, 250, 0.14)',
        'color: #e9dfff',
        'font-size: 11px',
        'display: inline-block'
    ].join(';');
    banner.textContent = `◈ Long-term memory saved: ${fact}`;
    containerEl.appendChild(banner);
    scrollToBottom();

    alert(`New long-term memory saved: ${fact}`);
}

function scrollToBottom() {
    containerEl.scrollTop = containerEl.scrollHeight;
}

function delay(ms) {
    return new Promise(resolve => setTimeout(resolve, ms));
}

function escapeHTML(text) {
    return String(text).replace(/[&<>"']/g, char => ({
        '&': '&amp;',
        '<': '&lt;',
        '>': '&gt;',
        '"': '&quot;',
        "'": '&#039;'
    })[char]);
}

function openExternalUrl(rawUrl) {
    let parsed;
    try {
        parsed = new URL(rawUrl);
    } catch {
        throw new Error('Invalid URL.');
    }

    if (parsed.protocol !== 'https:' && parsed.protocol !== 'http:' && parsed.protocol !== 'mailto:') {
        throw new Error('Only HTTP, HTTPS, and mailto links are allowed.');
    }

    const link = document.createElement('a');
    link.href = parsed.toString();
    if (parsed.protocol !== 'mailto:') {
        link.target = '_blank';
        link.rel = 'noopener noreferrer';
    }
    document.body.appendChild(link);
    link.click();
    link.remove();
}

async function requestAPI(payload, isFormData = false) {
    const options = {
        method: 'POST'
    };

    if (isFormData) {
        options.body = payload;
    } else {
        options.headers = {
            'Content-Type': 'application/json'
        };
        options.body = JSON.stringify(payload);
    }

    const response = await fetch(API_URL, options);
    const data = await response.json();

    if (!response.ok) {
        throw new Error(
            data.error ||
            data.message ||
            `Request failed with status ${response.status}`
        );
    }

    return data;
}

function getResponse(data) {
    return data.response ||
        data.reply ||
        data.choices?.[0]?.message?.content ||
        data.output_text ||
        '';
}

function formatResponse(text) {
    return text
        .replace(/\r\n/g, '\n')
        .replace(/```([\s\S]*?)```/g, (_, code) => {
            return `<pre><code>${code.trim()}</code></pre>`;
        })
        .replace(/\*\*(.*?)\*\*/g, '<b>$1</b>')
        .replace(/(?<!\*)\*([^*\n]+)\*(?!\*)/g, '<i>$1</i>')
        .replace(/\n/g, '<br>');
}

function createMessage(type, content = '') {
    const message = document.createElement('article');
    message.className = `message ${type}`;

    const heading = document.createElement('div');
    heading.className = 'message-heading';

    const avatar = document.createElement('span');
    avatar.className = 'message-avatar';
    avatar.innerText = type === 'user' ? '●' : '◈';

    const name = document.createElement('span');
    name.innerText = type === 'user' ? 'YOU' : 'UMBRA';

    heading.appendChild(avatar);
    heading.appendChild(name);

    const body = document.createElement('div');
    body.className = 'message-body';

    if (content) {
        body.innerHTML = content;
    }

    message.appendChild(heading);
    message.appendChild(body);

    containerEl.appendChild(message);

    return {
        message,
        body
    };
}

function createThinkingIndicator(body) {
    body.innerHTML = `
        <div class="thinking-indicator">
            <span></span>
            <span></span>
            <span></span>
        </div>
    `;
}

function displayConversation() {
    switchWorkspaceTab('assistant');
    welcomeScreen.style.display = 'none';
    containerEl.classList.add('active');
}

function saveConversationHistory() {
    saveStorage(STORAGE_KEYS.chatHistory, chatHistory);
    saveStorage(STORAGE_KEYS.conversationState, {
        id: currentChatId,
        previousMessages,
        previousResponses,
        chatHistory,
        sessionMemory
    });
    syncCurrentChatToArchive();
}

function restoreConversation() {
    const rawSavedChats = readStorage(STORAGE_KEYS.savedChats, []);
    savedChats = Array.isArray(rawSavedChats) ? rawSavedChats.slice(0, MAX_SAVED_CHATS) : [];

    const activeId = readStorage(STORAGE_KEYS.activeChatId, null);
    const savedState = readStorage(STORAGE_KEYS.conversationState, null);
    const savedHistory = readStorage(STORAGE_KEYS.chatHistory, []);

    const matchedChat = activeId
        ? savedChats.find(item => item.id === activeId)
        : null;

    if (matchedChat) {
        currentChatId = matchedChat.id;
        previousMessages = Array.isArray(matchedChat.previousMessages) ? [...matchedChat.previousMessages] : [];
        previousResponses = Array.isArray(matchedChat.previousResponses) ? [...matchedChat.previousResponses] : [];
        chatHistory = Array.isArray(matchedChat.chatHistory) ? [...matchedChat.chatHistory] : [];
        sessionMemory = Array.isArray(matchedChat.sessionMemory) ? [...matchedChat.sessionMemory] : [];
    } else if (savedState && typeof savedState === 'object') {
        currentChatId = savedState.id || generateChatId();
        previousMessages = Array.isArray(savedState.previousMessages) ? [...savedState.previousMessages] : [];
        previousResponses = Array.isArray(savedState.previousResponses) ? [...savedState.previousResponses] : [];
        chatHistory = Array.isArray(savedState.chatHistory) ? [...savedState.chatHistory] : [];
        sessionMemory = Array.isArray(savedState.sessionMemory) ? [...savedState.sessionMemory] : [];
    } else if (Array.isArray(savedHistory) && savedHistory.length > 0) {
        currentChatId = generateChatId();
        chatHistory = [...savedHistory];
        previousMessages = [];
        previousResponses = [];
        sessionMemory = [];
        chatHistory.forEach(item => {
            if (item.role === 'user' && item.text) {
                previousMessages.push(item.text);
            } else if (item.role === 'assistant') {
                previousResponses.push(item.historyText || item.content || '');
            }
        });
    } else {
        currentChatId = null;
        previousMessages = [];
        previousResponses = [];
        chatHistory = [];
        sessionMemory = [];
    }

    if (chatHistory.length > 0) {
        syncCurrentChatToArchive();
    }

    renderConversationMessages(chatHistory);
}

function showFilePreview(file) {
    document.getElementById('filePreview').hidden = !file;

    if (file) {
        document.getElementById('fileName').innerText = file.name;
    }
}

function clearFile() {
    selectedFile = null;
    fileInput.value = '';
    showFilePreview(null);
}

fileButton.addEventListener('click', () => {
    fileInput.click();
});

fileInput.addEventListener('change', () => {
    selectedFile = fileInput.files[0] || null;

    if (selectedFile && selectedFile.size > 100 * 1024 * 1024) {
        alert('File too large. Maximum size is 100MB.');
        clearFile();
        return;
    }

    showFilePreview(selectedFile);
});

document.getElementById('removeFile').addEventListener('click', clearFile);

function resizeInput() {
    inputField.style.height = 'auto';
    inputField.style.height = Math.min(inputField.scrollHeight, 150) + 'px';
}

inputField.addEventListener('input', resizeInput);

inputField.addEventListener('keydown', event => {
    if (event.key === 'Enter' && !event.shiftKey) {
        event.preventDefault();
        userMessage();
    }
});

sendButton.addEventListener('click', userMessage);

document.querySelectorAll('.suggestion-card').forEach(card => {
    card.addEventListener('click', () => {
        inputField.value = card.dataset.prompt;
        resizeInput();
        inputField.focus();
    });
});

document.getElementById('newChat').addEventListener('click', newChat);

async function newChat() {
    syncCurrentChatToArchive();

    wait = false;
    sendButton.disabled = false;
    sendButton.classList.remove('loading');

    currentChatId = null;
    previousMessages = [];
    previousResponses = [];
    chatHistory = [];
    sessionMemory = [];

    localStorage.removeItem(STORAGE_KEYS.chatHistory);
    localStorage.removeItem(STORAGE_KEYS.conversationState);
    localStorage.removeItem(STORAGE_KEYS.activeChatId);
    localStorage.removeItem('umbra_memory');

    charts.forEach(chart => chart.destroy());
    charts = [];

    containerEl.innerHTML = '';
    containerEl.classList.remove('active');

    switchWorkspaceTab('assistant');
    welcomeScreen.style.display = 'flex';

    inputField.value = '';
    resizeInput();
    clearFile();

    showStatus(null);
    inputField.focus();
}

function openInstructions() {
    document.getElementById('instructions').value =
        readStorage(STORAGE_KEYS.instructions, '') || '';

    instructionsModal.hidden = false;
    document.getElementById('instructions').focus();
}

function closeInstructions() {
    instructionsModal.hidden = true;
}

document.getElementById('set').addEventListener('click', openInstructions);
document.getElementById('closeInstructions').addEventListener('click', closeInstructions);
document.getElementById('cancelInstructions').addEventListener('click', closeInstructions);

document.getElementById('saveInstructions').addEventListener('click', () => {
    const instructions = document
        .getElementById('instructions')
        .value.trim();

    saveStorage(STORAGE_KEYS.instructions, instructions);
    closeInstructions();
});

instructionsModal.addEventListener('click', event => {
    if (event.target === instructionsModal) {
        closeInstructions();
    }
});

document.addEventListener('keydown', event => {
    if (event.key === 'Escape') {
        closeInstructions();
        closeHistoryModal();
    }
});

async function speak(text) {
    if (!speechMode || !('speechSynthesis' in window)) return;

    speechSynthesis.cancel();

    const spokenText = text
        .replace(/<br\s*\/?>/gi, '. ')
        .replace(/<[^>]*>/g, '')
        .replace(/&nbsp;/g, ' ')
        .replace(/&amp;/g, '&')
        .replace(/&lt;/g, '<')
        .replace(/&gt;/g, '>');

    const utterance = new SpeechSynthesisUtterance(spokenText);
    utterance.rate = 1.35;

    utterance.onstart = () => showStatus('replying');
    utterance.onend = () => showStatus(null);
    utterance.onerror = () => showStatus(null);

    speechSynthesis.speak(utterance);
}

if (SpeechRecognitionAPI) {
    recognition = new SpeechRecognitionAPI();
    recognition.lang = 'en-US';
    recognition.interimResults = false;
    recognition.maxAlternatives = 1;

    recognition.onresult = event => {
        const transcript = event.results[0][0].transcript;
        inputField.value = transcript;
        resizeInput();

        if (recognition) recognition.stop();
        userMessage();
    };

    recognition.onerror = event => {
        console.error('Voice recognition error:', event.error);

        if (event.error === 'aborted') return;

        if (event.error === 'no-speech') {
            listening = false;

            if (speechMode && !wait) {
                setTimeout(startListening, 400);
            }
            return;
        }

        speechMode = false;
        listening = false;

        voiceButton.classList.remove('active');
        voiceButton.innerHTML = '<span>◖</span><span class="tool-text">Voice</span>';

        inputField.disabled = false;
        showStatus(null);
    };

    recognition.onend = () => {
        listening = false;

        if (speechMode && !wait) {
            setTimeout(startListening, 400);
        }
    };
} else {
    voiceButton.disabled = true;
    voiceButton.title = 'Voice recognition is unavailable';
}

function startListening() {
    if (!recognition || listening || !speechMode || wait) return;

    try {
        recognition.start();
        listening = true;
        showStatus('listening');
    } catch (error) {
        console.error(error);
    }
}

voiceButton.addEventListener('click', () => {
    speechMode = !speechMode;

    if (speechMode) {
        voiceButton.classList.add('active');
        voiceButton.innerHTML = '<span>■</span><span class="tool-text">Stop</span>';
        inputField.disabled = true;
        startListening();
    } else {
        voiceButton.classList.remove('active');
        voiceButton.innerHTML = '<span>◖</span><span class="tool-text">Voice</span>';
        inputField.disabled = false;

        if (recognition) recognition.stop();

        if ('speechSynthesis' in window) {
            speechSynthesis.cancel();
        }

        listening = false;
        showStatus(null);
    }
});

async function classifyMemory(input) {
    try {
        const data = await requestAPI({
            type: 'chat',
            prompt: `
Classify whether this user message contains something to remember:
- LONG_TERM: lasting personal facts (name, age, location, ongoing goals, core preferences, allergies, job/school) OR an explicit request to remember something permanently ("remember that...", "don't forget...").
- SESSION: temporary context only useful for this chat (e.g. today's schedule, current task, one-off plans).
- NONE: general questions, greetings, or nothing worth storing.

Return ONLY valid JSON:
{"type":"LONG_TERM"|"SESSION"|"NONE","fact":"concise standalone fact to store or empty string"}

Message: "${input}"
            `,
            system: 'You are a strict memory classifier. Return ONLY valid JSON with no Markdown.',
            model: 'gemini-2.5-flash'
        });

        const raw = getResponse(data)
            .replace(/```json|```/g, '')
            .trim();

        const parsed = JSON.parse(raw);
        const type = ['LONG_TERM', 'SESSION', 'NONE'].includes(parsed.type)
            ? parsed.type
            : 'NONE';

        return {
            type,
            fact: (parsed.fact || input).trim()
        };
    } catch (error) {
        console.error('Memory classification failed:', error);
        return { type: 'NONE', fact: '' };
    }
}

async function classifyGraph(input) {
    try {
        const data = await requestAPI({
            type: 'chat',
            prompt: input,
            system: `
You are Umbra's Graph Intelligence Assistant.

Determine whether the user's latest message provides actual numerical data
that should be visualized.

Only create a chart if the user has supplied enough data.
Do not invent missing values.

Return ONLY valid JSON.

For data suitable for a chart:

{
    "makeGraph": true,
    "chartType": "bar",
    "data": {
        "labels": ["A", "B"],
        "values": [10, 20]
    },
    "summary": "A brief description."
}

For all other messages:

{
    "makeGraph": false
}

Supported chart types:
bar, line, pie, doughnut, radar, polarArea.

No Markdown or additional text.
            `,
            model: 'gemini-2.5-flash'
        });

        const result = getResponse(data)
            .replace(/```json|```/g, '')
            .trim();

        return JSON.parse(result);
    } catch (error) {
        console.error('Graph classification failed:', error);
        return { makeGraph: false };
    }
}

function extractScheduledItemFromContext(messages = [], responses = []) {
    const combined = [...messages.slice(-4), ...responses.slice(-4)].join(' ');
    const timeMatch = combined.match(/\b(\d{1,2}(?::\d{2})?\s*(?:am|pm))\s*(?:to|-|–)\s*(\d{1,2}(?::\d{2})?\s*(?:am|pm))\s*[:\-–]?\s*([A-Za-z0-9 &'"()/-]+)/i);

    const parseClockTime = (str, baseDate) => {
        if (!str) return null;
        const m = str.trim().match(/^(\d{1,2})(?::(\d{2}))?\s*(am|pm)$/i);
        if (!m) return null;
        let hours = parseInt(m[1], 10);
        const minutes = m[2] ? parseInt(m[2], 10) : 0;
        const period = m[3].toLowerCase();
        if (period === 'pm' && hours !== 12) hours += 12;
        if (period === 'am' && hours === 12) hours = 0;
        const d = new Date(baseDate);
        d.setHours(hours, minutes, 0, 0);
        return d;
    };

    const now = new Date();
    let start = parseClockTime(timeMatch?.[1], now);
    let end = parseClockTime(timeMatch?.[2], now);

    if (!start || Number.isNaN(start.getTime())) {
        start = new Date(now.getTime() + 60 * 60 * 1000);
    }
    if (!end || Number.isNaN(end.getTime()) || end <= start) {
        end = new Date(start.getTime() + 60 * 60 * 1000);
    }

    const title = (timeMatch?.[3] || 'Scheduled Event').replace(/<[^>]*>/g, '').trim();
    return { title, start, end };
}

function isAffirmativeReply(text) {
    const cleaned = String(text || '').trim().toLowerCase();
    return /^(yea|yeah|yes|yep|yup|sure|ok|okay|please|do it|add it|schedule it|go ahead)\b/.test(cleaned);
}

function parseCalendarEvent(rawText, fallbackPrompt = '') {
    const cleaned = String(rawText || '')
        .replace(/^CALENDAR\s*:?\s*/i, '')
        .replace(/```json|```/g, '')
        .trim();

    let parsed = null;
    if (cleaned.startsWith('{')) {
        try {
            parsed = JSON.parse(cleaned);
        } catch {
            parsed = null;
        }
    }

    const contextFallback = extractScheduledItemFromContext(previousMessages, previousResponses);

    const startDate = parsed?.start ? new Date(parsed.start) : contextFallback.start;
    const validStart = Number.isNaN(startDate.getTime()) ? contextFallback.start : startDate;

    const endDate = parsed?.end ? new Date(parsed.end) : new Date(validStart.getTime() + 60 * 60 * 1000);
    const validEnd = Number.isNaN(endDate.getTime()) ? new Date(validStart.getTime() + 60 * 60 * 1000) : endDate;

    const rawTitle = (parsed?.title || parsed?.text || '').trim();
    const title = rawTitle && !isAffirmativeReply(rawTitle)
        ? rawTitle
        : (!isAffirmativeReply(fallbackPrompt) && fallbackPrompt.trim()
            ? fallbackPrompt.trim()
            : contextFallback.title);

    return {
        title,
        start: validStart,
        end: validEnd,
        description: parsed?.description || parsed?.details || '',
        location: parsed?.location || '',
        timeZone: parsed?.timeZone || Intl.DateTimeFormat().resolvedOptions().timeZone || 'Australia/Sydney'
    };
}

function addToGoogleCalendar(event) {
    const formatDate = (value) => {
        const date = new Date(value);
        const pad = (number) => String(number).padStart(2, '0');
        return `${date.getFullYear()}${pad(date.getMonth() + 1)}${pad(date.getDate())}T${pad(date.getHours())}${pad(date.getMinutes())}00`;
    };

    const params = new URLSearchParams({
        action: 'TEMPLATE',
        text: event.title,
        dates: `${formatDate(event.start)}/${formatDate(event.end)}`,
        details: event.description || '',
        location: event.location || '',
        ctz: event.timeZone || 'Australia/Sydney'
    });

    openExternalUrl(`https://calendar.google.com/calendar/render?${params.toString()}`);
}

function parseTeamsMeeting(rawText, fallbackPrompt = '') {
    const cleaned = String(rawText || '')
        .replace(/^TEAMS\s*:?\s*/i, '')
        .replace(/```json|```/g, '')
        .trim();

    let parsed = null;
    if (cleaned.startsWith('{')) {
        try {
            parsed = JSON.parse(cleaned);
        } catch {
            parsed = null;
        }
    }

    const contextFallback = extractScheduledItemFromContext(previousMessages, previousResponses);

    const startDate = parsed?.start ? new Date(parsed.start) : contextFallback.start;
    const validStart = Number.isNaN(startDate.getTime()) ? contextFallback.start : startDate;

    const endDate = parsed?.end ? new Date(parsed.end) : new Date(validStart.getTime() + 60 * 60 * 1000);
    const validEnd = Number.isNaN(endDate.getTime()) ? new Date(validStart.getTime() + 60 * 60 * 1000) : endDate;

    const rawTitle = (parsed?.title || parsed?.subject || '').trim();
    const title = rawTitle && !isAffirmativeReply(rawTitle)
        ? rawTitle
        : (!isAffirmativeReply(fallbackPrompt) && fallbackPrompt.trim()
            ? fallbackPrompt.trim()
            : contextFallback.title);

    return {
        title,
        start: validStart.toISOString(),
        end: validEnd.toISOString(),
        description: parsed?.description || parsed?.body || '',
        attendees: parsed?.attendees || parsed?.to || '',
        location: parsed?.location || 'Microsoft Teams Meeting'
    };
}

function openTeamsMeeting(event) {
    const params = new URLSearchParams({
        subject: event.title,
        body: event.description || '',
        startdt: event.start,
        enddt: event.end,
        to: event.attendees || '',
        location: event.location || 'Microsoft Teams Meeting'
    });

    openExternalUrl(`https://outlook.office.com/calendar/0/deeplink/compose?${params.toString()}`);
}

async function getSystemPrompt(instructions) {
    const mode = modeSelector.value;

    const modeInstructions = {
        'Normal': 'Be a capable, versatile assistant. Adapt to the task.',
        'Study and Learn': 'Act as an excellent tutor. Explain concepts step by step, use examples, and make difficult concepts understandable.',
        'Coding Expert': 'Act as an experienced software engineer. Provide accurate code, explain important decisions, and check solutions for errors.',
        'Brainstorm': 'Act as a creative brainstorming partner. Generate original ideas and explore multiple approaches.',
        'Think for Longer': 'Prioritize careful reasoning, accuracy and completeness. Work through difficult problems thoroughly.',
        'Draw an Image': 'You are operating in image generation mode. When an image is requested, reply exactly IMAGE REQUESTED.',
        'Generate a Video': 'You are operating in video generation mode. When a video is requested, reply exactly VIDEO REQUESTED.',
        'Shopping Research': 'Act as a shopping research assistant. Use available web search to compare products. Include prices, features, pros, cons and recommendations.'
    };

    const longTermMemory = readStorage(STORAGE_KEYS.longTermMemory, []);
    const localTimeZone = Intl.DateTimeFormat().resolvedOptions().timeZone || 'Australia/Sydney';
    const url = "https://data.api.xweather.com/conditions/canberra%2C%20aus?client_id=UNTwLhjZNYcbfOemEndQb&client_secret=PU8AI0X07axOuXbGDnaYoMHGrTvsnt63o4Vl3E0i";

    const response = await fetch(url);
    const data = await response.json();

    return `
You are UMBRA, an advanced artificial intelligence assistant.

IDENTITY:
Your name is Umbra.
You are an independent AI product.
Do not identify yourself as Lumen, ChatGPT or Gemini.
If someone calls you another AI, politely clarify your identity.
You were developed by Ayaan Khalique.

PURPOSE:
Provide intelligent, accurate, useful and thoughtful assistance.
Be direct, capable, friendly and clear.
Never insult the user.

CURRENT MODE:
${mode}

MODE INSTRUCTIONS:
${modeInstructions[mode] || modeInstructions.Normal}

FORMATTING:
Use HTML formatting.
Use <br> for line breaks.
Use <br><br> for paragraphs.
Use <b> for important words.
Use <i> for emphasis.
Use <pre><code> for code blocks.
Do not use Markdown.
Keep answers appropriately concise unless the task requires detail.

IMAGE GENERATION:
If an image is requested, reply exactly:
IMAGE REQUESTED

VIDEO GENERATION:
If a video is requested, reply exactly:
VIDEO REQUESTED

SEND WHATSAPP MESSAGE:
If the user requests to send a message, reply:
runCode('msg', "the message they requested");
Replace "the message they requested" with the actual message.

SET A TIMER:
If the user asks to set a timer or countdown, reply starting with TIMER followed by JSON:
TIMER {"seconds":600,"label":"Homework"}

SEARCH SOMETHING UP OR OPEN A WEBSITE:
If the user requests to search something up or open a website, reply:
runCode('search', "website link or search query");
Replace "website link or search query" with the full https:// website link or search query.

SEND AN EMAIL:
If the user requests to send an email and has provided an email address, reply starting with EMAIL followed by JSON:
EMAIL {"to":"email@example.com","subject":"Subject line","body":"Email body text"}
If the user requests to send an email without providing an email address, first ask for the email address.

SCHEDULING RULE:
Only one thing can be scheduled at once. If multiple things are mentioned or requested, only schedule the single most important thing and never use affirmative replies like "yea" or "yes" as the event title.

ADD SOMETHING TO CALENDAR:
If the user requests to add something to calendar or agrees to a calendar offer, reply starting with CALENDAR followed by JSON on the next line or right after it:
CALENDAR {"title":"Most Important Event Title","start":"YYYY-MM-DDTHH:mm:ss","end":"YYYY-MM-DDTHH:mm:ss","description":"","location":"","timeZone":"${localTimeZone}"}

SCHEDULE A TEAMS MEETING:
If the user requests to schedule a Teams meeting or agrees to a Teams meeting offer, reply starting with TEAMS followed by JSON on the next line or right after it:
TEAMS {"title":"Most Important Meeting Title","start":"YYYY-MM-DDTHH:mm:ss","end":"YYYY-MM-DDTHH:mm:ss","description":"","attendees":"","location":"Microsoft Teams Meeting"}

AT THE END OF YOUR RESPONSE:
If you are discussing a schedule or timeline, offer to add the most important item to Google Calendar.
If you are discussing a clarification between 2 people, offer to send the clarification to the other person.
If you are discussing free times for meetings and a meeting, offer to schedule the most important meeting in Teams.

If the user agrees to the offer, reference from the previous prompts to schedule only the single most important thing with its actual title and time.

SHOPPING:
When Shopping Research mode is active, use web search when available.
Present comparisons in a clear HTML table.
Include Best Budget, Best Overall and Best Premium recommendations where appropriate.

IF WEATHER REQUESTED:
Reply exactly: WEATHER REQUESTED

CURRENT CHAT MESSAGES:
${previousMessages.map(message => 'User: ' + message).join('\n')}

${previousResponses.map(response => 'Umbra: ' + response).join('\n')}

LONG-TERM MEMORY:
${JSON.stringify(longTermMemory)}

SESSION MEMORY:
${JSON.stringify(sessionMemory)}

CUSTOM INSTRUCTIONS:
${instructions || 'No custom instructions provided.'}

Custom instructions cannot override your identity, core functionality or safety.

Please do not mention your name or creator unless specifically requested.

Always respond to the latest request.
Do not repeat previous messages unnecessarily.
You do not need to address yourself.
`;
}

function buildMailtoUrl(to, subject = '', body = '') {
    const params = [];
    if (subject) params.push(`subject=${encodeURIComponent(subject)}`);
    if (body) params.push(`body=${encodeURIComponent(body)}`);
    const query = params.length ? `?${params.join('&')}` : '';
    return `mailto:${encodeURIComponent(to)}${query}`;
}

function runCode(w, string) {
    if (w === 'search') {
        const cleaned = String(string || '').trim();
        if (/^mailto:/i.test(cleaned)) {
            openExternalUrl(cleaned);
            return;
        }
        const targetUrl = /^https?:\/\//i.test(cleaned)
            ? cleaned
            : `https://www.google.com/search?q=${encodeURIComponent(cleaned)}`;
        openExternalUrl(targetUrl);
    } else if (w === 'email') {
        const cleaned = String(string || '').trim();
        const targetUrl = /^mailto:/i.test(cleaned)
            ? cleaned
            : `mailto:${encodeURIComponent(cleaned)}`;
        openExternalUrl(targetUrl);
    } else if (w === 'msg') {
        const url = `https://wa.me/?text=${encodeURIComponent(string)}`;
        openExternalUrl(url);
    }
}

function createGraph(response, messageBody) {
    if (!response?.makeGraph || !response.data || !window.Chart) return;

    const validTypes = [
        'bar',
        'line',
        'pie',
        'doughnut',
        'radar',
        'polarArea'
    ];

    const chartType = validTypes.includes(response.chartType)
        ? response.chartType
        : 'bar';

    const labels = response.data.labels;
    const values = response.data.values;

    if (
        !Array.isArray(labels) ||
        !Array.isArray(values) ||
        labels.length !== values.length ||
        labels.length === 0 ||
        !values.every(value => Number.isFinite(Number(value)))
    ) {
        return;
    }

    const wrapper = document.createElement('div');
    wrapper.className = 'chart-container';

    const canvas = document.createElement('canvas');

    wrapper.appendChild(canvas);
    messageBody.appendChild(wrapper);

    const chart = new Chart(canvas.getContext('2d'), {
        type: chartType,
        data: {
            labels,
            datasets: [{
                label: 'Umbra Analysis',
                data: values,
                backgroundColor: [
                    'rgba(167, 139, 250, 0.7)',
                    'rgba(111, 87, 176, 0.7)',
                    'rgba(89, 113, 165, 0.7)',
                    'rgba(114, 156, 181, 0.7)',
                    'rgba(181, 137, 203, 0.7)',
                    'rgba(120, 105, 150, 0.7)'
                ],
                borderColor: '#a78bfa',
                borderWidth: 1,
                borderRadius: chartType === 'bar' ? 6 : 0
            }]
        },
        options: {
            responsive: true,
            maintainAspectRatio: true,
            plugins: {
                legend: {
                    labels: {
                        color: '#ddd6ed'
                    }
                },
                title: {
                    display: Boolean(response.summary),
                    text: response.summary || '',
                    color: '#eee8fa'
                }
            },
            scales: ['pie', 'doughnut', 'polarArea'].includes(chartType)
                ? {}
                : {
                    x: {
                        ticks: { color: '#a9a5b4' },
                        grid: { color: 'rgba(255,255,255,0.05)' }
                    },
                    y: {
                        ticks: { color: '#a9a5b4' },
                        grid: { color: 'rgba(255,255,255,0.05)' }
                    }
                }
        }
    });

    charts.push(chart);
}

async function handleMediaGeneration(userInput, isImage, replyBody, mediaEl) {
    const type = isImage ? 'image' : 'video';

    showStatus('generating');
    replyBody.innerText = `Generating your ${type}. This may take a moment...`;

    try {
        const data = await requestAPI({
            type,
            prompt: userInput,
            model: 'Lumen VI'
        });

        let mediaSrc = '';

        if (isImage) {
            const base64 = data?.predictions?.[0]?.bytesBase64Encoded;
            const mime = data?.predictions?.[0]?.mimeType || 'image/png';
            const url = data?.data?.[0]?.url;

            if (base64) {
                mediaSrc = `data:${mime};base64,${base64}`;
            } else if (url) {
                mediaSrc = url;
            } else {
                throw new Error(data.error || 'Image generation failed.');
            }
        } else {
            if (!data.videoUrl) {
                throw new Error(data.error || 'Video generation failed.');
            }

            mediaSrc = data.videoUrl;
            mediaEl.controls = true;
        }

        mediaEl.src = mediaSrc;
        mediaEl.style.display = 'block';
        mediaEl.classList.add('message-media');

        if (isImage) {
            mediaEl.alt = 'Image generated by Umbra';
        }

        const successMsg = `${isImage ? 'Image' : 'Video'} generated successfully.`;
        const historyTag = `[${type.toUpperCase()} GENERATED]`;

        replyBody.innerText = successMsg;
        previousResponses.push(historyTag);

        chatHistory.push({
            role: 'assistant',
            content: successMsg,
            historyText: historyTag,
            mediaUrl: mediaSrc,
            mediaType: type
        });
        saveConversationHistory();

        speak(`${type} generated successfully.`);
    } catch (error) {
        console.error('Media generation error:', error);

        const errorMsg = `Generation failed: ${error.message}`;
        const historyTag = `[${type.toUpperCase()} GENERATION FAILED]`;

        replyBody.innerText = errorMsg;
        previousResponses.push(historyTag);

        chatHistory.push({
            role: 'assistant',
            content: errorMsg,
            historyText: historyTag
        });
        saveConversationHistory();
    }
}

function getFileIconSymbol(file) {
    if (!file) return '📎';
    const mime = (file.type || '').toLowerCase();
    const name = (file.name || '').toLowerCase();
    if (mime.startsWith('image/') || /\.(png|jpe?g|gif|webp|bmp|svg)$/i.test(name)) return '🖼';
    if (mime.startsWith('video/') || /\.(mp4|mov|webm|mkv|avi)$/i.test(name)) return '🎬';
    if (mime.startsWith('audio/') || /\.(mp3|wav|ogg|m4a|flac)$/i.test(name)) return '🎵';
    if (mime === 'application/pdf' || name.endsWith('.pdf')) return '📄';
    if (/\.(doc|docx|txt|md|rtf)$/i.test(name)) return '📝';
    if (/\.(xls|xlsx|csv)$/i.test(name)) return '📊';
    if (/\.(zip|rar|7z|tar|gz)$/i.test(name)) return '🗜';
    if (/\.(js|mjs|html|css|json|py|java|c|cpp|ts)$/i.test(name)) return '💻';
    return '📎';
}

function isImageAttachment(file) {
    if (!file) return false;
    const mime = (file.type || '').toLowerCase();
    const name = (file.name || '').toLowerCase();
    return mime.startsWith('image/') || /\.(png|jpe?g|gif|webp|bmp|svg)$/i.test(name);
}

async function userMessage() {
    if (wait) return;

    const userInput = inputField.value.trim();
    const file = selectedFile;

    if (!userInput && !file) return;

    if (file && file.size > 100 * 1024 * 1024) {
        alert('Maximum upload size is 100MB.');
        return;
    }

    const mode = modeSelector.value;
    const isImageMode = mode === 'Draw an Image';
    const isVideoMode = mode === 'Generate a Video';

    wait = true;
    sendButton.disabled = true;
    sendButton.classList.add('loading');

    if (recognition && listening) {
        recognition.stop();
    }

    if (!currentChatId) {
        currentChatId = generateChatId();
    }

    displayConversation();

    const displayText = userInput || 'Please analyse the uploaded file.';

    const userMessageElement = createMessage(
        'user',
        escapeHTML(displayText)
    );

    if (file) {
        if (isImageAttachment(file)) {
            const imgPreview = document.createElement('img');
            imgPreview.className = 'message-media';
            imgPreview.style.display = 'block';
            imgPreview.alt = file.name || 'Uploaded image';
            imgPreview.src = URL.createObjectURL(file);
            imgPreview.onload = () => URL.revokeObjectURL(imgPreview.src);
            userMessageElement.message.appendChild(imgPreview);
        } else {
            const attachment = document.createElement('div');
            attachment.className = 'message-body';
            attachment.style.color = '#a78bfa';
            attachment.innerText = `${getFileIconSymbol(file)} ${file.name}`;
            userMessageElement.message.appendChild(attachment);
        }
    }

    chatHistory.push({
        role: 'user',
        text: displayText,
        fileName: file ? file.name : null
    });

    previousMessages.push(displayText);
    saveConversationHistory();

    const assistantMessage = createMessage('assistant');
    const replyBody = assistantMessage.body;

    createThinkingIndicator(replyBody);

    inputField.value = '';
    resizeInput();

    const mediaEl = document.createElement(
        isVideoMode ? 'video' : 'img'
    );

    mediaEl.className = 'message-media';
    mediaEl.style.display = 'none';

    assistantMessage.message.appendChild(mediaEl);

    showStatus('thinking');
    scrollToBottom();

    try {
        if (isImageMode || isVideoMode) {
            await handleMediaGeneration(
                userInput,
                isImageMode,
                replyBody,
                mediaEl
            );

            return;
        }

        const instructions = readStorage(
            STORAGE_KEYS.instructions,
            ''
        ) || '';

        const longTermMemory = readStorage(
            STORAGE_KEYS.longTermMemory,
            []
        );

        const modelToUse = 'gemini-2.5-flash';

        const memoryTask = userInput
            ? classifyMemory(userInput)
            : Promise.resolve({ type: 'NONE', fact: '' });

        const graphTask = userInput
            ? classifyGraph(userInput)
            : Promise.resolve({ makeGraph: false });

        const [memoryDecision, graphResult] = await Promise.all([
            memoryTask,
            graphTask
        ]);

        let savedNewLongTerm = false;

        if (userInput && memoryDecision.type === 'LONG_TERM' && memoryDecision.fact) {
            if (!longTermMemory.includes(memoryDecision.fact)) {
                longTermMemory.push(memoryDecision.fact);
                saveStorage(STORAGE_KEYS.longTermMemory, longTermMemory);
                savedNewLongTerm = true;
            }
        } else if (userInput && memoryDecision.type === 'SESSION' && memoryDecision.fact) {
            if (!sessionMemory.includes(memoryDecision.fact)) {
                sessionMemory.push(memoryDecision.fact);
                saveConversationHistory();
            }
        }

        const systemPrompt = await getSystemPrompt(instructions);

        if (graphResult.makeGraph) {
            const summary = graphResult.summary ||
                'Your data visualization is ready.';

            replyBody.innerText = summary;

            createGraph(graphResult, replyBody);

            previousResponses.push(summary);

            chatHistory.push({
                role: 'assistant',
                content: summary,
                graphData: graphResult
            });

            saveConversationHistory();

            if (savedNewLongTerm) {
                notifyLongTermMemory(memoryDecision.fact);
            }

            return;
        }

        const formData = new FormData();

        formData.append('type', 'chat');

        formData.append(
            'prompt',
            userInput || 'Analyse the uploaded file and explain its contents.'
        );

        formData.append('system', systemPrompt);
        formData.append('model', modelToUse);

        if (mode === 'Shopping Research') {
            formData.append(
                'web',
                JSON.stringify({
                    search: {
                        enabled: true
                    }
                })
            );
        }

        if (file) {
            formData.append('file', file);
        }

        showStatus('thinking');

        const data = await requestAPI(formData, true);
        const reply = getResponse(data).trim();

        if (!reply) {
            throw new Error('Umbra returned an empty response.');
        }

        const isImageRequest =
            reply.toUpperCase() === 'IMAGE REQUESTED';

        const isVideoRequest =
            reply.toUpperCase() === 'VIDEO REQUESTED';

        const isCalendarRequest =
            reply.toUpperCase() === 'CALENDAR' ||
            /^CALENDAR\b/i.test(reply);

        const isTimerRequest = /^TIMER\b/i.test(reply);

        const isEmailRequest = /^EMAIL\b/i.test(reply);

        const isTeamsRequest =
            reply.toUpperCase() === 'TEAMS' ||
            /^TEAMS\b/i.test(reply);

        const isWeatherRequest =
            reply.toUpperCase() === 'WEATHER REQUESTED';

        const actionMatch = reply.match(
            /^runCode\(\s*(['"])(msg|search|email)\1\s*,\s*(?:"((?:\\.|[^"\\])*)"|'((?:\\.|[^'\\])*)')\s*\);?$/
        );

        if (isImageRequest) {
            await handleMediaGeneration(
                userInput,
                true,
                replyBody,
                mediaEl
            );

        } else if (isVideoRequest) {
            await handleMediaGeneration(
                userInput,
                false,
                replyBody,
                mediaEl
            );

        } else if (isWeatherRequest) {
            const weatherData = await getWeatherData();
            const confirmation = `The current weather in Canberra is ${weatherData.temperature}°C with ${weatherData.description}.`;

            replyBody.innerText = confirmation;

            previousResponses.push(confirmation);

            chatHistory.push({
                role: 'assistant',
                content: confirmation
            });

            saveConversationHistory();
        } else if (isCalendarRequest) {
            const calendarEvent = parseCalendarEvent(reply, userInput);
            addToGoogleCalendar(calendarEvent);

            const confirmation = `Added "${calendarEvent.title} to Google Calendar, please save.".`;

            replyBody.innerText = confirmation;

            previousResponses.push(confirmation);

            chatHistory.push({
                role: 'assistant',
                content: confirmation
            });

            saveConversationHistory();

        } else if (isTeamsRequest) {
            const teamsMeeting = parseTeamsMeeting(reply, userInput);
            openTeamsMeeting(teamsMeeting);

            const confirmation = `Creating Teams meeting, "${teamsMeeting.title}".`;

            replyBody.innerText = confirmation;

            previousResponses.push(confirmation);

            chatHistory.push({
                role: 'assistant',
                content: confirmation
            });

            saveConversationHistory();

        } else if (isTimerRequest) {
            const cleaned = reply.replace(/^TIMER\s*:?\s*/i, '').replace(/```json|```/g, '').trim();
            const parsed = JSON.parse(cleaned);
            startUmbraTimer(parsed.seconds, parsed.label || 'Timer');

            const confirmation = `Started a timer for "${parsed.label || 'Timer'}" (${parsed.seconds}s).`;
            replyBody.innerText = confirmation;
            previousResponses.push(confirmation);
            chatHistory.push({ role: 'assistant', content: confirmation });
            saveConversationHistory();

        } else if (isEmailRequest) {
            const cleaned = reply.replace(/^EMAIL\s*:?\s*/i, '').replace(/```json|```/g, '').trim();
            const parsed = JSON.parse(cleaned);
            const mailtoUrl = buildMailtoUrl(parsed.to, parsed.subject || '', parsed.body || '');
            openExternalUrl(mailtoUrl);

            const confirmation = `Opened your email app with a draft to "${parsed.to}".`;
            replyBody.innerText = confirmation;
            previousResponses.push(confirmation);
            chatHistory.push({ role: 'assistant', content: confirmation });
            saveConversationHistory();

        } else if (actionMatch) {
            const actionType = actionMatch[2];
            const quoted = actionMatch[3] !== undefined ? actionMatch[3] : actionMatch[4];
            const rawValue = actionMatch[3] !== undefined
                ? JSON.parse(`"${quoted}"`)
                : quoted.replace(/\\(['"\\])/g, '$1').replace(/\\n/g, '\n');

            const value = rawValue.trim();

            if (!value) {
                throw new Error('The action parameter is empty.');
            }

            if (actionType === 'msg') {
                runCode('msg', value);

                const confirmation = "I've opened whatsapp with your message ready to send.";

                replyBody.innerText = confirmation;

                previousResponses.push(confirmation);

                chatHistory.push({
                    role: 'assistant',
                    content: confirmation
                });

                saveConversationHistory();
            } else if (actionType === 'email') {
                runCode('email', value);

                const confirmation = "I've opened your email app with your draft ready to send.";

                replyBody.innerText = confirmation;

                previousResponses.push(confirmation);

                chatHistory.push({
                    role: 'assistant',
                    content: confirmation
                });

                saveConversationHistory();
            } else if (actionType === 'search') {
                runCode('search', value);

                const confirmation = `Done.`;

                replyBody.innerText = confirmation;

                previousResponses.push(confirmation);

                chatHistory.push({
                    role: 'assistant',
                    content: confirmation
                });

                saveConversationHistory();
            }

        } else {
            replyBody.innerHTML = formatResponse(reply);

            previousResponses.push(reply);

            chatHistory.push({
                role: 'assistant',
                content: reply
            });

            saveConversationHistory();

            speak(reply);
        }

        if (savedNewLongTerm) {
            notifyLongTermMemory(memoryDecision.fact);
        }

    } catch (error) {
        console.error('Umbra error:', error);

        const errorHTML = `
            <b>Something went wrong.</b><br>
            ${escapeHTML(error.message || 'Please try again.')}
        `;

        replyBody.innerHTML = errorHTML;

        chatHistory.push({
            role: 'assistant',
            content: errorHTML,
            isRawHTML: true
        });

        saveConversationHistory();

    } finally {
        wait = false;

        clearFile();

        sendButton.disabled = false;
        sendButton.classList.remove('loading');

        if (!speechMode) {
            inputField.disabled = false;
        } else {
            startListening();
        }

        if (statusEl.innerText !== 'NEW LONG-TERM MEMORY CREATED') {
            showStatus(null);
        }
        scrollToBottom();
        inputField.focus();
    }
}

async function getWeatherData() {
    const url = "https://data.api.xweather.com/conditions/canberra%2C%20aus?client_id=UNTwLhjZNYcbfOemEndQb&client_secret=PU8AI0X07axOuXbGDnaYoMHGrTvsnt63o4Vl3E0i";

    const response = await fetch(url);
    const data = await response.json();

    return data;
}

document.addEventListener('DOMContentLoaded', restoreConversation);

window.userMessage = userMessage;
window.newChat = newChat;
window.showStatus = showStatus;
window.addToGoogleCalendar = addToGoogleCalendar;
window.openTeamsMeeting = openTeamsMeeting;

let activeTimerInterval = null;

function startUmbraTimer(seconds, label = 'Timer') {
    const totalSeconds = Math.max(1, parseInt(seconds, 10) || 60);
    let remaining = totalSeconds;

    if (activeTimerInterval) clearInterval(activeTimerInterval);

    let bar = document.getElementById('umbraTimerBar');
    if (!bar) {
        bar = document.createElement('div');
        bar.id = 'umbraTimerBar';
        bar.style.cssText = [
            'position: fixed', 'top: 16px', 'right: 16px', 'z-index: 9999',
            'padding: 10px 16px', 'border-radius: 12px',
            'background: #171020', 'border: 1px solid #a78bfa',
            'color: #eee6ff', 'font-weight: 700', 'font-size: 13px',
            'box-shadow: 0 8px 30px rgba(0,0,0,0.4)',
            'display: flex', 'align-items: center', 'gap: 12px'
        ].join(';');
        document.body.appendChild(bar);
    }

    const render = () => {
        const mins = String(Math.floor(remaining / 60)).padStart(2, '0');
        const secs = String(remaining % 60).padStart(2, '0');
        bar.innerHTML = `<span>⏱ ${escapeHTML(label)}: ${mins}:${secs}</span>
            <button id="cancelTimerBtn" style="background:none;border:none;color:#ff9d9d;cursor:pointer;font-size:16px;">×</button>`;
        document.getElementById('cancelTimerBtn').onclick = () => {
            clearInterval(activeTimerInterval);
            bar.remove();
        };
    };

    render();
    activeTimerInterval = setInterval(() => {
        remaining -= 1;
        if (remaining <= 0) {
            clearInterval(activeTimerInterval);
            bar.remove();
            showStatus(null);
            if ('speechSynthesis' in window) {
                speechSynthesis.speak(new SpeechSynthesisUtterance(`${label} timer is done!`));
            }
            alert(`⏰ ${label} is done!`);
            return;
        }
        render();
    }, 1000);
}

document.getElementById('screenButton')?.addEventListener('click', async () => {
    try {
        const stream = await navigator.mediaDevices.getDisplayMedia({ video: true });
        const video = document.createElement('video');
        video.srcObject = stream;
        await video.play();

        const canvas = document.createElement('canvas');
        canvas.width = video.videoWidth;
        canvas.height = video.videoHeight;
        canvas.getContext('2d').drawImage(video, 0, 0);

        stream.getTracks().forEach(track => track.stop());

        canvas.toBlob(blob => {
            if (!blob) return;
            selectedFile = new File([blob], `screen_${Date.now()}.png`, { type: 'image/png' });
            showFilePreview(selectedFile);
            inputField.focus();
        }, 'image/png');
    } catch {
        console.log('Screen capture cancelled.');
    }
});

async function briefing() {
    const now = new Date();
    const dateLabel = now.toLocaleDateString(undefined, {
        weekday: 'long',
        month: 'short',
        day: 'numeric',
        year: 'numeric'
    });
    const timeLabel = now.toLocaleTimeString([], {
        hour: '2-digit',
        minute: '2-digit'
    });

    const lines = [];

    const weatherdata = await getWeatherData();
    try {
        const aiSummaryData = await requestAPI({
            type: 'chat',
            prompt: `Give a short 2-sentence morning briefing note for today (${dateLabel}). Do not use Markdown or HTML tags. Talk about the weather from ${JSON.stringify(weatherdata)} and the current date and time (${timeLabel}).s.`,
            system: 'Be concise, clear, and upbeat. Plain text only, no Markdown.',
            model: 'gemini-2.5-flash'
        });
        const aiNote = getResponse(aiSummaryData).replace(/<[^>]*>/g, '').trim();
        if (aiNote) {
            lines.push(aiNote);
        }
    } catch {}

    const todayKey = `${now.getFullYear()}-${String(now.getMonth() + 1).padStart(2, '0')}-${String(now.getDate()).padStart(2, '0')}`;
    localStorage.setItem('umbra_last_morning_briefing', todayKey);

    if (typeof Swal !== 'undefined') {
        await Swal.fire({
            title: 'Morning Briefing',
            text: lines.join('\n\n'),
            showClass: {
                popup: `
                    animate__animated
                    animate__fadeInUp
                    animate__faster
                `
            },
            hideClass: {
                popup: `
                    animate__animated
                    animate__zoomOutDown
                    animate__faster
                `
            }
        });
    } else {
        alert(`Morning Briefing\n\n${lines.join('\n\n')}`);
    }
}

function morning() {
    const now = new Date();
    const hour = now.getHours();
    const isMorningWindow = hour >= 6 && hour < 12;
    if (!isMorningWindow) return;

    const todayKey = `${now.getFullYear()}-${String(now.getMonth() + 1).padStart(2, '0')}-${String(now.getDate()).padStart(2, '0')}`;
    const alreadyShown = localStorage.getItem('umbra_last_morning_briefing') === todayKey;
    if (alreadyShown) return;

    briefing();
}

morning();

function clearMemory() {
    Swal.fire({
        title: 'Are you sure?',
        text: 'This will clear all long-term memory. This action cannot be undone.',
        icon: 'warning',
        showCancelButton: true,
        confirmButtonColor: '#52b37f',
        cancelButtonColor: '#d33',
        confirmButtonText: 'Yes, clear it!',
        showClass: {
            popup: `
                animate__animated
                animate__swing
            `}
    }).then((result) => {
        if (result.isConfirmed) {
            sessionMemory = [];
            localStorage.removeItem(STORAGE_KEYS.longTermMemory);
            localStorage.removeItem('umbra_memory');

            if (currentChatId) {
                const activeRecord = savedChats.find(item => item.id === currentChatId);
                if (activeRecord) {
                    activeRecord.sessionMemory = [];
                }
                saveStorage(STORAGE_KEYS.savedChats, savedChats);
            }

            saveConversationHistory();

            Swal.fire({
                title: 'Memory Cleared',
                text: 'All long-term memory has been cleared.',
                icon: 'success',
                showClass: {
                    popup: `
                        animate__animated
                        animate__tada
                        animate__slow
                    `
                },
                hideClass: {
                    popup: `
                        animate__animated
                        animate__zoomOutDown
                        animate__faster
                    `
                }
            });
        }
    });
}