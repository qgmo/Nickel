/*
 * Copyright 2025 QiguaiAAAA
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 * 版权所有 2025 QiguaiAAAA
 * 根据Apache许可证第2.0版（“本许可证”）许可；
 * 除非符合本许可证的规定，否则你不得使用此文件。
 * 你可以在此获取本许可证的副本：
 *
 * http://www.apache.org/licenses/LICENSE-2.0
 *
 * 除非所适用法律要求或经书面同意，在本许可证下分发的软件是“按原样”分发的，
 * 没有任何形式的担保或条件，不论明示或默示。
 * 请查阅本许可证了解有关本许可证下许可和限制的具体要求。
 * 中文译文来自开放原子开源基金会，非官方译文，如有疑议请以英文原文为准
 */

package moe.qingu.nickel.command.node.literal;

import moe.qingu.nickel.command.claim.ClaimResult;
import moe.qingu.nickel.command.exception.NickelException;
import moe.qingu.nickel.command.exception.NickelPermissionException;
import moe.qingu.nickel.command.node.ICommandNode;
import moe.qingu.nickel.neume.Neumes;
import moe.qingu.nickel.reader.InputReader;
import moe.qingu.nickel.command.suggestor.Suggestion;
import moe.qingu.nickel.text.builder.TextBuilder;
import moe.qingu.nickel.command.context.ExecuteContext;
import moe.qingu.nickel.command.context.SuggestContext;
import moe.qingu.nickel.command.node.IDocumentaryNode;
import moe.qingu.nickel.command.node.functional.PermitNode;
import moe.qingu.nickel.command.branch.CommandBranch;

import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import java.util.Collections;
import java.util.Objects;

import static moe.qingu.nickel.text.Texts.plain;
import static moe.qingu.nickel.text.Texts.translation;

/**
 * 单字面量节点，可以通过匹配对应的字面量来确定下一步的执行节点，该节点不是一个可选节点。
 * @see LiteralsNode
 * @author QiguaiAAAA
 */
public class LiteralNode<S,B> extends PermitNode<S,B> implements IDocumentaryNode<S,B> {

    protected final @Nonnull String literal;

    protected CommandBranch currentBranch;

    public LiteralNode(@Nonnull final String literal,
                       @Nullable final ICommandNode<? super S, ? super B> childNode){
        super(childNode);
        this.literal= Objects.requireNonNull(literal);
    }

    @Nonnull
    public String getLiteral() {
        return literal;
    }

    @Nonnull
    @Override
    public ClaimResult claim(@Nonnull final InputReader<? extends S> input) {
        input.skipWhitespaces();
        if(input.canRead()){
            final String token = input.readToken();
            if(input.canRead()) return literal.equals(token) ? ClaimResult.YES: ClaimResult.NO;
            else return literal.startsWith(token)? ClaimResult.MAYBE: ClaimResult.NO;
        }else return ClaimResult.UNKNOWN;
    }

    @Override
    public void execute(@Nonnull final InputReader<? extends S> input,
                        @Nonnull final ExecuteContext<? extends S> context) throws NickelException {
        if(!checkPermission(context)) throw new NickelPermissionException();
        final @Nonnull String token = input.readToken();
        if(!literal.equals(token)) input.panic(translation("nickel.command.functional.literal.non_match").arg(this.literal,token));
        if(childNode != null) context.enter(childNode);
    }

    @Nullable
    @Override
    public Suggestion suggest(@Nonnull final InputReader<? extends S> input,
                              @Nonnull final SuggestContext<? extends S,? extends B> context) throws NickelException {
        if(!input.isRemainingEmpty()){
            final @Nonnull String token = input.readToken();
            if(!input.canRead()) return literal.startsWith(token)? new Suggestion(this,Collections.singletonList(literal)):null;
            return childNode == null? null : context.enter(childNode);
        }else return new Suggestion(this,Collections.singletonList(literal));
    }

    @Nonnull
    @Override
    public CommandBranch branch() {
        this.currentBranch = super.branch();
        currentBranch.concat(Neumes.literal(this.literal));
        return currentBranch;
    }

    @Nonnull
    @Override
    public TextBuilder<?> getDocument() {
        return plain(literal);
    }
}
